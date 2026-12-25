//! Exact incremental classification for the validated direct-clause HT arm.
//!
//! The adapter keeps three kinds of reusable evidence:
//!
//! * monotone verdicts (UNSAT under addition, SAT under deletion);
//! * clash-free completion-graph snapshots, replayed against monotone additions;
//! * signature-component dependencies, used to leave independent probes intact.
//!
//! Graphs are retained only for the global and per-class probes. Pair
//! countermodel probes keep their verdict but not another full graph, avoiding
//! quadratic graph retention.
//!
//! Every uncertain case runs a fresh complete HT probe. A failed model replay is
//! never interpreted as UNSAT, and a declined fresh probe aborts the transaction.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use crate::incremental::{IncrementalReasoningError, IncrementalResult};
use crate::json_io::{JAtom, JClause, JTerm};
use crate::orchestrate::cb_to_ht::{self, CardDefJson, HAtom, HtClause, NativeAboxJson, TInput};
use crate::tableau::hypertableau::{Ht, HtModelSnapshot};
use crate::tableau::{Atom, CLit, Clause, C, R};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HtChangeKind {
    Addition,
    Removal,
    Replacement,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct HtDeltaStats {
    pub reused_probes: usize,
    pub resumed_models: usize,
    pub rebuilt_probes: usize,
    pub reused_edges: usize,
    pub new_edges: usize,
    pub reused_subsumptions: usize,
    pub new_subsumptions: usize,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct QoDeltaStats {
    pub reused_queries: usize,
    pub rebuilt_queries: usize,
    pub reused_subsumptions: usize,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct BridgeDeltaStats {
    pub reused_queries: usize,
    pub rebuilt_queries: usize,
    pub reused_subsumptions: usize,
}

#[derive(Clone)]
struct ProbeRecord {
    /// `true` means the probe seed is satisfiable.
    sat: bool,
    snapshot: Option<HtModelSnapshot>,
    root_label: BTreeSet<String>,
    snapshot_layout: u64,
}

impl ProbeRecord {
    fn edge_count(&self) -> usize {
        self.snapshot
            .as_ref()
            .map_or(0, HtModelSnapshot::edge_count)
    }
}

#[derive(Clone)]
struct CompiledHt {
    concepts: Vec<String>,
    roles: Vec<String>,
    clauses: Vec<HtClause>,
    queries: Vec<C>,
    number: bool,
    nominals: Vec<C>,
    native_abox: NativeAboxJson,
    card_defs: Vec<CardDefJson>,
    chains: Vec<(R, R, R)>,
    transitive: Vec<R>,
    inverse: bool,
}

impl CompiledHt {
    fn instantiate(&self) -> Result<Ht, IncrementalReasoningError> {
        // KM's own hypertableau is switched off (`tableau::own_ht_refusal`);
        // the incremental adapter has no Lean-checked mode. Its callers fall
        // back to the bridge or CB sessions.
        if !crate::tableau::own_ht_test_override() {
            return Err(IncrementalReasoningError::HtDeferred {
                detail: crate::tableau::OWN_HT_OFF_MESSAGE.to_string(),
            });
        }
        let mut clauses = Vec::with_capacity(self.clauses.len());
        for clause in &self.clauses {
            clauses.push(Clause::new(
                clause
                    .body
                    .iter()
                    .map(atom_of)
                    .collect::<Result<Vec<_>, _>>()?,
                clause
                    .head
                    .iter()
                    .map(atom_of)
                    .collect::<Result<Vec<_>, _>>()?,
            ));
        }
        let mut ht = Ht::new(clauses);
        ht.set_number(self.number);
        ht.set_nominals(self.nominals.clone());
        if self.native_abox.complete {
            let individuals = self
                .native_abox
                .individuals
                .iter()
                .map(|individual| {
                    Ok((
                        compact_concepts(&individual.proxies)?,
                        compact_concepts(&individual.assertions)?,
                    ))
                })
                .collect::<Result<Vec<_>, IncrementalReasoningError>>()?;
            let roles = self
                .native_abox
                .role_assertions
                .iter()
                .map(|&(role, source, target)| Ok((compact_role(role)?, source, target)))
                .collect::<Result<Vec<_>, IncrementalReasoningError>>()?;
            ht.set_native_abox(individuals, self.native_abox.different.clone(), roles);
        }
        if !self.chains.is_empty() || !self.transitive.is_empty() {
            ht.set_chains(self.chains.clone(), self.transitive.clone());
        }
        if !self.card_defs.is_empty() {
            let definitions = self
                .card_defs
                .iter()
                .map(|definition| {
                    Ok((
                        compact_concept(definition.marker)?,
                        definition.min,
                        definition.n,
                        compact_role(definition.role)?,
                        compact_concept(definition.filler)?,
                        definition.exact,
                    ))
                })
                .collect::<Result<Vec<_>, IncrementalReasoningError>>()?;
            ht.set_card_defs_raw(&definitions);
        }
        // These two paths change only worklist maintenance. They are already
        // differentially checked by the HT suite and make repeated probes viable.
        ht.set_fast_tableau();
        Ok(ht)
    }

    fn query_names(&self) -> Vec<String> {
        self.queries
            .iter()
            .filter_map(|&id| self.concepts.get(id as usize).cloned())
            .collect()
    }

    fn id_of(&self, name: &str) -> Option<C> {
        self.concepts
            .iter()
            .position(|candidate| candidate == name)
            .and_then(|id| C::try_from(id).ok())
    }

    fn name_of(&self, id: C) -> Option<&str> {
        self.concepts.get(id as usize).map(String::as_str)
    }

    fn stable_prefix_of(&self, next: &Self) -> bool {
        next.concepts.starts_with(&self.concepts)
            && next.roles.starts_with(&self.roles)
            && next.clauses.starts_with(&self.clauses)
            && self.number == next.number
            && self.nominals == next.nominals
            && self.native_abox == next.native_abox
            && self.card_defs == next.card_defs
            && self.chains == next.chains
            && self.transitive == next.transitive
            && self.inverse == next.inverse
    }

    /// State installed outside the HT clause vector.  Clause dependency
    /// analysis cannot see changes to any of these fields, so they must not
    /// inherit probe verdicts under an asserted source-level change kind.
    fn installed_side_state_eq(&self, next: &Self) -> bool {
        self.number == next.number
            && self.nominals == next.nominals
            && self.native_abox == next.native_abox
            && self.card_defs == next.card_defs
            && self.chains == next.chains
            && self.transitive == next.transitive
            && self.inverse == next.inverse
    }
}

/// Retained taxonomy state for the production QO certify-or-defer mechanism.
/// QO itself owns each rebuilt component; this adapter only reuses rows whose
/// source-signature component is disconnected from the transaction delta.
pub(crate) struct IncrementalQoClassifier {
    source_clauses: Vec<JClause>,
    compiled: CompiledHt,
    result: IncrementalResult,
}

impl IncrementalQoClassifier {
    pub(crate) fn new_typed(
        clauses: &[JClause],
        input: TInput,
    ) -> Result<Self, IncrementalReasoningError> {
        let compiled = compile_typed_ht_mode(input, true)?;
        let result = classify_qo_queries(&compiled, &compiled.queries)?;
        Ok(Self {
            source_clauses: clauses.to_vec(),
            compiled,
            result,
        })
    }

    pub(crate) fn result(&self) -> IncrementalResult {
        self.result.clone()
    }

    pub(crate) fn updated_typed(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
        input: TInput,
    ) -> Result<(Self, QoDeltaStats), IncrementalReasoningError> {
        let compiled = compile_typed_ht_mode(input, true)?;
        let queries = compiled.query_names();
        let side_state_changed = !self.compiled.installed_side_state_eq(&compiled);
        let mut anchors = compiled_anchors(&self.compiled);
        anchors.extend(compiled_anchors(&compiled));
        let mut affected =
            affected_concepts(&self.source_clauses, candidate, changed_clauses, &queries, &anchors);
        if side_state_changed || self.result.inconsistent || kind == HtChangeKind::Replacement {
            affected.extend(queries.iter().cloned());
        }

        let mut rebuilt_ids: Vec<C> = affected
            .iter()
            .filter_map(|name| compiled.id_of(name))
            .collect();
        // QO reports global inconsistency as every queried class being UNSAT.
        // Keep one previously satisfiable anchor in a partial run so that an
        // all-UNSAT affected component cannot masquerade as global inconsistency.
        if affected.len() < queries.len() && !self.result.inconsistent {
            if let Some(anchor) = queries.iter().find(|name| {
                !affected.contains(*name)
                    && !self
                        .result
                        .subsumptions
                        .get(*name)
                        .is_some_and(|supers| supers.iter().any(|s| s == "owl:Nothing"))
            }) {
                if let Some(id) = compiled.id_of(anchor) {
                    rebuilt_ids.push(id);
                }
            }
        }
        rebuilt_ids.sort_unstable();
        rebuilt_ids.dedup();

        let rebuilt = classify_qo_queries(&compiled, &rebuilt_ids)?;
        let mut result = if rebuilt.inconsistent {
            // A newly inconsistent ontology entails the complete taxonomy.
            result_from_inconsistent_queries(&queries)
        } else {
            let mut merged = self.result.clone();
            merged.inconsistent = false;
            merged
                .subsumptions
                .retain(|subject, _| !affected.contains(subject));
            for (subject, supers) in rebuilt.subsumptions {
                if affected.contains(&subject) {
                    merged.subsumptions.insert(subject, supers);
                }
            }
            for query in &queries {
                merged.subsumptions.entry(query.clone()).or_default();
            }
            merged
                .subsumptions
                .retain(|subject, _| queries.contains(subject));
            merged
        };
        // A removal from a globally inconsistent state was rebuilt above over
        // every query, so this also reconstructs its complete consistent taxonomy.
        result.dropped = 0;
        result.unresolved.clear();

        let reused_subsumptions = retained_pair_count(&self.result, &result);
        let stats = QoDeltaStats {
            reused_queries: queries.len().saturating_sub(affected.len()),
            rebuilt_queries: affected.len(),
            reused_subsumptions,
        };
        Ok((
            Self {
                source_clauses: candidate.to_vec(),
                compiled,
                result,
            },
            stats,
        ))
    }
}

/// Retained taxonomy rows for the production Konclude-derived bridge.
/// Rebuilt rows always go through the bridge's complete-answer-or-defer path;
/// this adapter never substitutes the legacy HT classifier.
pub(crate) struct IncrementalBridgeClassifier {
    source_clauses: Vec<JClause>,
    input: TInput,
    side_fingerprint: Vec<u8>,
    result: IncrementalResult,
}

impl IncrementalBridgeClassifier {
    pub(crate) fn new_typed(
        clauses: &[JClause],
        input: TInput,
    ) -> Result<Self, IncrementalReasoningError> {
        let side_fingerprint = bridge_side_fingerprint(&input)?;
        let classification =
            crate::konclude_ht::bridge::bridged_classify(&input).ok_or_else(|| {
                IncrementalReasoningError::HtDeferred {
                    detail: "bridge incremental initialization deferred".into(),
                }
            })?;
        let result = bridge_result(&input, classification, None);
        Ok(Self {
            source_clauses: clauses.to_vec(),
            input,
            side_fingerprint,
            result,
        })
    }

    /// Install an exact result already produced by the automatic supervisor.
    ///
    /// The isolated automatic bridge route can spend most of its budget on a
    /// full taxonomy. Repeating that same classification merely to open an
    /// incremental session defeats the retained-state contract. The caller
    /// supplies the supervisor's exact public-query projection; every changed
    /// subject still goes through `bridged_classify_queries`, and an honest
    /// bridge defer remains an exact-rebuild fallback.
    pub(crate) fn from_exact_result(
        clauses: &[JClause],
        input: TInput,
        result: IncrementalResult,
    ) -> Result<Self, IncrementalReasoningError> {
        if result.dropped != 0 || !result.unresolved.is_empty() {
            return Err(IncrementalReasoningError::HtDeferred {
                detail: "cannot seed bridge session from an incomplete result".into(),
            });
        }
        let side_fingerprint = bridge_side_fingerprint(&input)?;
        Ok(Self {
            source_clauses: clauses.to_vec(),
            input,
            side_fingerprint,
            result,
        })
    }

    pub(crate) fn result(&self) -> IncrementalResult {
        self.result.clone()
    }

    pub(crate) fn result_ref(&self) -> &IncrementalResult {
        &self.result
    }

    pub(crate) fn updated_typed(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
        input: TInput,
    ) -> Result<(Self, BridgeDeltaStats), IncrementalReasoningError> {
        self.updated_typed_with_activation(candidate, changed_clauses, kind, input, false)
    }

    /// The caller must establish the positive Horn source-profile boundary for
    /// both revisions. All other bridge clients retain component invalidation.
    pub(crate) fn updated_typed_with_activation(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
        input: TInput,
        positive_horn_source: bool,
    ) -> Result<(Self, BridgeDeltaStats), IncrementalReasoningError> {
        self.updated_typed_with_source_activation(candidate, changed_clauses, kind, input,
            positive_horn_source, false)
    }

    pub(crate) fn source_axioms_match(&self, expected: &[crate::json_io::SourceAxiomMeta]) -> bool {
        self.input.source_axioms == expected
    }

    /// `source_covered` requires exact source TBox coverage for both revisions,
    /// identical public IRI ownership and unchanged complete source RBoxes.
    pub(crate) fn updated_typed_with_source_activation(
        &self, candidate: &[JClause], changed_clauses: &[JClause], kind: HtChangeKind,
        input: TInput, positive_horn_source: bool, source_covered: bool,
    ) -> Result<(Self, BridgeDeltaStats), IncrementalReasoningError> {
        self.updated_typed_with_source_module(candidate, changed_clauses, kind, input,
            positive_horn_source, source_covered, |_, _| None)
    }

    /// A source module callback is eligible only after all source-locality
    /// guards pass. Declining the module retains the complete-input fallback.
    pub(crate) fn updated_typed_with_source_module(
        &self, candidate: &[JClause], changed_clauses: &[JClause], kind: HtChangeKind,
        input: TInput, positive_horn_source: bool, source_covered: bool,
        reclassify: impl FnOnce(&TInput, &[usize]) -> Option<crate::konclude_ht::bridge::BridgedClassification>,
    ) -> Result<(Self, BridgeDeltaStats), IncrementalReasoningError> {
        let side_fingerprint = bridge_side_fingerprint(&input)?;
        let queries = bridge_query_names(&input);
        let old_queries = bridge_query_names(&self.input);
        let source_activation = if source_covered && !self.result.inconsistent {
            positive_source_side_fingerprint(&self.input)
                .zip(positive_source_side_fingerprint(&input))
                .filter(|(old,new)| old == new)
                .and_then(|_| {
                    let global = input.role_domains.iter().chain(&input.role_ranges)
                        .map(|(_,id)| input.concepts.get(*id).cloned()).collect::<Option<Vec<_>>>()?;
                    crate::incremental_activation::source_affected(
                        &self.input.source_axioms, &input.source_axioms, &queries, &global)
                })
        } else { None };
        let source_reuse = source_activation.is_some();
        let side_changed = !source_reuse
            && (self.side_fingerprint != side_fingerprint || old_queries != queries);
        let activation = source_activation.or_else(|| if positive_horn_source && !side_changed && !self.result.inconsistent
            && !input.number && input.nominals.is_empty() && input.nominal_abox.is_empty()
            && input.native_abox.is_empty() && input.rule_data_roles.is_none()
            && input.rule_source_classes.is_none() && input.rule_source_abox.is_none()
            && changed_clauses.iter().all(|c| !clause_symbols(c).iter().any(|s| matches!(s, Symbol::Role(_))))
        {
            // Roles are universally available in the abstraction. Their typed
            // domains/ranges therefore contribute global concept premises.
            input.role_domains.iter().chain(&input.role_ranges)
                .map(|(_, id)| input.concepts.get(*id).cloned())
                .collect::<Option<Vec<_>>>()
                .and_then(|global| crate::incremental_activation::affected(
                    &self.source_clauses, candidate, changed_clauses, &queries, &global))
        } else { None });
        let mut affected = activation.unwrap_or_else(|| {
            let mut anchors = input_anchors(&self.input);
            anchors.extend(input_anchors(&input));
            affected_concepts(&self.source_clauses, candidate, changed_clauses, &queries, &anchors)
        });
        // A concept-only replacement has the same dependency boundary as an
        // addition plus a removal: `affected_concepts` walks both snapshots
        // from every removed and inserted symbol.  Rebuilding every query here
        // discarded otherwise independent bridge rows whenever the frontend
        // represented one source edit as a normalized-clause replacement.
        // Typed side changes, inconsistency, role-bearing changes, and global
        // clauses still invalidate all queries through the guards above and
        // inside `affected_concepts`.
        let has_rules = |input: &TInput| input.rule_data_roles.is_some()
            || input.rule_source_classes.is_some() || input.rule_source_abox.is_some();
        if side_changed || self.result.inconsistent || has_rules(&self.input) || has_rules(&input) {
            affected.extend(queries.iter().cloned());
        }
        let mut deletion_reproved = false;
        if source_reuse && std::env::var_os("KM_INCREMENTAL_DELETION_SUPPORT").is_some()
            && !crate::tableau::ht_lean_certification_requested()
        {
            if let Some(supported) = crate::incremental_deletion::supported_rows_with_background(
                &self.input.source_axioms, &input.source_axioms, &queries, &affected, &self.result, Some(&input),
            ) {
                if std::env::var_os("KM_TIMING").is_some() {
                    eprintln!("bridge incremental deletion supported_rows={} invalidated_before={}", supported.len(), affected.len());
                }
                affected.retain(|q| !supported.contains(q));
                deletion_reproved = true;
            }
        }
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!(
                "bridge incremental delta kind={kind:?} side_changed={side_changed} source_locality={source_reuse} inconsistent={} queries={} affected={}",
                self.result.inconsistent,
                queries.len(),
                affected.len()
            );
        }
        // Preserve first-position lookup semantics while avoiding one full
        // concept-vector scan per affected symbol on large updates.
        let mut concept_ids = HashMap::with_capacity(input.concepts.len());
        for (id, name) in input.concepts.iter().enumerate() {
            concept_ids.entry(name.as_str()).or_insert(id);
        }
        let mut rebuilt_ids: Vec<usize> = affected
            .iter()
            .filter_map(|name| concept_ids.get(name.as_str()).copied())
            .collect();
        rebuilt_ids.sort_unstable();
        rebuilt_ids.dedup();

        // Pure deletion preserves the prior global model. If every invalidated
        // row has a fresh source proof, no consistency or subject probe remains.
        let module_result = if deletion_reproved && rebuilt_ids.is_empty() {
            Some(crate::konclude_ht::bridge::BridgedClassification {
                consistent: true, unsatisfiable: Vec::new(), subsumptions: Vec::new(),
            })
        } else if source_reuse { reclassify(&input, &rebuilt_ids) } else { None };
        let classification = module_result.or_else(||
            crate::konclude_ht::bridge::bridged_classify_queries(&input, &rebuilt_ids)).ok_or_else(
                || IncrementalReasoningError::HtDeferred {
                    detail: "bridge incremental subject reclassification deferred".into(),
                },
            )?;
        let rebuilt = bridge_result(&input, classification, Some(&rebuilt_ids));
        // Subject queries can find every changed class unsatisfiable without
        // reporting that the ontology itself is inconsistent. Only a complete
        // classification separates the two cases.
        let changed_all_unsatisfiable = !rebuilt.inconsistent
            && queries.iter().any(|query| affected.contains(query))
            && queries.iter().filter(|query| affected.contains(*query)).all(|query| {
                rebuilt
                    .subsumptions
                    .get(query)
                    .is_some_and(|supers| supers.iter().any(|name| name == "owl:Nothing"))
            });
        // Without any class to query, only a complete run decides consistency.
        if changed_all_unsatisfiable || queries.is_empty() {
            let next = Self::new_typed(candidate, input)?;
            let stats = BridgeDeltaStats {
                reused_queries: 0,
                rebuilt_queries: queries.len(),
                reused_subsumptions: retained_pair_count(&self.result, &next.result),
            };
            return Ok((next, stats));
        }
        let query_set: HashSet<&str> = queries.iter().map(String::as_str).collect();
        let result = if rebuilt.inconsistent {
            result_from_inconsistent_queries(&queries)
        } else {
            let mut merged = self.result.clone();
            merged.inconsistent = false;
            merged
                .subsumptions
                .retain(|subject, _| !affected.contains(subject));
            for (subject, supers) in rebuilt.subsumptions {
                // Source-level closure can emit incidental rows outside the
                // requested subjects. Those rows are not a complete replacement
                // for the exact retained taxonomy of an unaffected subject.
                if affected.contains(&subject) {
                    merged.subsumptions.insert(subject, supers);
                }
            }
            for query in &queries {
                merged.subsumptions.entry(query.clone()).or_default();
            }
            merged
                .subsumptions
                .retain(|subject, _| query_set.contains(subject.as_str()));
            merged.dropped = 0;
            merged.unresolved.clear();
            merged
        };
        let stats = BridgeDeltaStats {
            reused_queries: queries.len().saturating_sub(affected.len()),
            rebuilt_queries: affected.len(),
            reused_subsumptions: retained_pair_count(&self.result, &result),
        };
        Ok((
            Self {
                source_clauses: candidate.to_vec(),
                input,
                side_fingerprint,
                result,
            },
            stats,
        ))
    }
}

fn bridge_query_names(input: &TInput) -> Vec<String> {
    input
        .queries
        .iter()
        .filter_map(|query| input.concepts.get(*query).cloned())
        .collect()
}

fn bridge_side_fingerprint(input: &TInput) -> Result<Vec<u8>, IncrementalReasoningError> {
    // Match TInput's wire fields and skip conditions exactly, without first
    // materializing clauses, source expressions or proof payloads that are
    // immediately discarded. Exhaustive destructuring forces added fields to
    // receive an explicit fingerprint decision.
    let TInput {
        rule_data_roles, rule_source_classes, rule_source_abox,
        concepts, roles, dropped, fenced, inverse, number,
        inverse_cardinality_role_separable, nominals, nominal_abox, native_abox,
        card_defs, cardinality_exact_pairs, cardinality_projection_complete,
        chains, transitive, role_domains, role_ranges, data_roles,
        source_axioms_complete,
        clauses: _, queries: _, source_axioms: _, definers: _,
        direct_projection_source: _, mixed_projection_source: _, bundle_projection_source: _,
        anytime_input: _, anytime_faithful: _,
    } = input;
    let mut side = serde_json::Map::new();
    macro_rules! field {
        ($name:ident, $keep:expr) => {
            if $keep {
                side.insert(stringify!($name).into(), serde_json::to_value($name)
                    .map_err(|error| IncrementalReasoningError::HtDeferred {
                        detail: format!("cannot fingerprint typed bridge state: {error}"),
                    })?);
            }
        };
    }
    field!(rule_data_roles, rule_data_roles.is_some());
    field!(rule_source_classes, rule_source_classes.is_some());
    field!(rule_source_abox, rule_source_abox.is_some());
    field!(concepts, true); field!(roles, true);
    field!(dropped, true); field!(fenced, true); field!(inverse, true); field!(number, true);
    field!(inverse_cardinality_role_separable, *inverse_cardinality_role_separable);
    field!(nominals, true);
    field!(nominal_abox, !nominal_abox.is_empty());
    field!(native_abox, !native_abox.is_empty());
    field!(card_defs, !card_defs.is_empty());
    field!(cardinality_exact_pairs, !cardinality_exact_pairs.is_empty());
    field!(cardinality_projection_complete, *cardinality_projection_complete);
    field!(chains, !chains.is_empty()); field!(transitive, !transitive.is_empty());
    field!(role_domains, !role_domains.is_empty()); field!(role_ranges, !role_ranges.is_empty());
    field!(data_roles, !data_roles.is_empty());
    field!(source_axioms_complete, *source_axioms_complete);
    serde_json::to_vec(&side).map_err(|error| IncrementalReasoningError::HtDeferred {
        detail: format!("cannot encode typed bridge fingerprint: {error}"),
    })
}

#[cfg(test)]
fn legacy_bridge_side_fingerprint(input: &TInput) -> Result<Vec<u8>, IncrementalReasoningError> {
    let mut side =
        serde_json::to_value(input).map_err(|error| IncrementalReasoningError::HtDeferred {
            detail: format!("cannot fingerprint typed bridge state: {error}"),
        })?;
    if let Some(object) = side.as_object_mut() {
        for derived_clause_state in [
            "clauses",
            "queries",
            "source_axioms",
            "definers",
            "direct_projection_source",
            "mixed_projection_source",
            "bundle_projection_source",
        ] {
            object.remove(derived_clause_state);
        }
    }
    serde_json::to_vec(&side).map_err(|error| IncrementalReasoningError::HtDeferred {
        detail: format!("cannot encode typed bridge fingerprint: {error}"),
    })
}

/// Source-based reuse additionally needs identical source
/// RBoxes, complete positive source metadata and a checked activation boundary.
/// This value compares only supported typed side constraints by their names.
fn positive_source_side_fingerprint(input: &TInput) -> Option<Vec<u8>> {
    // Deliberately exhaustive: an added typed field must receive an explicit
    // treatment instead of silently disappearing from reuse admission.
    let TInput {
        rule_data_roles, rule_source_classes, rule_source_abox,
        concepts, roles, queries, dropped, fenced, inverse, number,
        inverse_cardinality_role_separable, nominals, nominal_abox, native_abox,
        card_defs, cardinality_exact_pairs, cardinality_projection_complete,
        chains, transitive, role_domains, role_ranges, data_roles,
        // These encode the changing theory, its generated implementation, or
        // its proof provenance. They are NOT certified by this side key.
        clauses: _, direct_projection_source: _, mixed_projection_source: _,
        bundle_projection_source: _, definers: _, source_axioms: _,
        source_axioms_complete: _,
        anytime_input: _, anytime_faithful: _,
    } = input;
    if rule_data_roles.is_some() || rule_source_classes.is_some() || rule_source_abox.is_some()
        || *dropped != 0 || !fenced.is_empty() || *number || !nominals.is_empty()
        || !nominal_abox.is_empty() || !native_abox.is_empty()
        || !card_defs.is_empty() || !cardinality_exact_pairs.is_empty()
        || !data_roles.is_empty()
    { return None; }
    if concepts.iter().collect::<BTreeSet<_>>().len() != concepts.len()
        || roles.iter().collect::<BTreeSet<_>>().len() != roles.len()
    { return None; }
    let public = queries.iter().map(|id| concepts.get(*id)).collect::<Option<BTreeSet<_>>>()?;
    if public.len() != queries.len() { return None; }
    // Generated domain/range markers need structural interpretation. Until
    // that is established, admit only public named class endpoints.
    let named_endpoint = |pairs: &[(usize, usize)]| -> Option<BTreeSet<(&String, &String)>> {
        pairs.iter().map(|(r,c)| {
            let c=concepts.get(*c)?;
            if !public.contains(c) { return None; }
            Some((roles.get(*r)?, c))
        }).collect()
    };
    let domains=named_endpoint(role_domains)?;
    let ranges=named_endpoint(role_ranges)?;
    let chains=chains.iter().map(|(a,b,c)| Some((roles.get(*a)?,roles.get(*b)?,roles.get(*c)?)))
        .collect::<Option<BTreeSet<_>>>()?;
    let transitive=transitive.iter().map(|r| roles.get(*r)).collect::<Option<BTreeSet<_>>>()?;
    let roles: BTreeSet<_> = roles.iter().collect();
    serde_json::to_vec(&(public, roles, inverse, inverse_cardinality_role_separable,
        cardinality_projection_complete, chains, transitive, domains, ranges)).ok()
}

fn bridge_result(
    input: &TInput,
    classification: crate::konclude_ht::bridge::BridgedClassification,
    subjects: Option<&[usize]>,
) -> IncrementalResult {
    let query_ids: Vec<usize> = subjects
        .map(Vec::from)
        .unwrap_or_else(|| input.queries.clone());
    let query_names: Vec<String> = query_ids
        .iter()
        .filter_map(|id| input.concepts.get(*id).cloned())
        .collect();
    if !classification.consistent {
        return result_from_inconsistent_queries(&query_names);
    }
    let mut relation: BTreeMap<String, BTreeSet<String>> = query_names
        .iter()
        .cloned()
        .map(|name| (name, BTreeSet::new()))
        .collect();
    for subject in classification.unsatisfiable {
        if let Some(name) = input.concepts.get(subject) {
            relation
                .entry(name.clone())
                .or_default()
                .insert("owl:Nothing".into());
        }
    }
    for (subject, object) in classification.subsumptions {
        if let (Some(subject), Some(object)) =
            (input.concepts.get(subject), input.concepts.get(object))
        {
            relation
                .entry(subject.clone())
                .or_default()
                .insert(object.clone());
        }
    }
    IncrementalResult {
        subsumptions: relation
            .into_iter()
            .map(|(subject, objects)| (subject, objects.into_iter().collect()))
            .collect(),
        inconsistent: false,
        dropped: 0,
        unresolved: Vec::new(),
    }
}

pub(crate) struct IncrementalHtClassifier {
    source_clauses: Vec<JClause>,
    compiled: CompiledHt,
    layout: u64,
    global: ProbeRecord,
    classes: BTreeMap<String, ProbeRecord>,
    pairs: BTreeMap<(String, String), ProbeRecord>,
    result: IncrementalResult,
}

impl IncrementalHtClassifier {
    pub(crate) fn new(clauses: &[JClause]) -> Result<Self, IncrementalReasoningError> {
        let compiled = compile_direct_ht(clauses)?;
        Self::from_compiled(clauses, compiled)
    }

    pub(crate) fn new_card_typed(
        clauses: &[JClause],
        input: TInput,
    ) -> Result<Self, IncrementalReasoningError> {
        let compiled = compile_card_typed_ht(input)?;
        Self::from_compiled(clauses, compiled)
    }

    pub(crate) fn new_nominal_ni_typed(
        clauses: &[JClause],
        input: TInput,
    ) -> Result<Self, IncrementalReasoningError> {
        let compiled = compile_nominal_ni_typed_ht(input)?;
        Self::from_compiled(clauses, compiled)
    }

    pub(crate) fn new_typed(
        clauses: &[JClause],
        input: TInput,
    ) -> Result<Self, IncrementalReasoningError> {
        let compiled = compile_typed_ht(input)?;
        Self::from_compiled(clauses, compiled)
    }

    fn from_compiled(
        clauses: &[JClause],
        compiled: CompiledHt,
    ) -> Result<Self, IncrementalReasoningError> {
        let layout = 0;
        let mut ht = compiled.instantiate()?;
        let global = fresh_probe(&mut ht, &[], &compiled, layout, true)?;
        let mut state = IncrementalHtClassifier {
            source_clauses: clauses.to_vec(),
            compiled,
            layout,
            global,
            classes: BTreeMap::new(),
            pairs: BTreeMap::new(),
            result: IncrementalResult {
                subsumptions: BTreeMap::new(),
                inconsistent: false,
                dropped: 0,
                unresolved: Vec::new(),
            },
        };
        state.classify_fresh_rest(&mut ht)?;
        Ok(state)
    }

    pub(crate) fn result(&self) -> IncrementalResult {
        self.result.clone()
    }

    pub(crate) fn pair_count(&self) -> usize {
        self.result.subsumptions.values().map(Vec::len).sum()
    }

    pub(crate) fn updated(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
    ) -> Result<(Self, HtDeltaStats), IncrementalReasoningError> {
        let compiled = compile_direct_ht(candidate)?;
        self.updated_compiled(candidate, changed_clauses, kind, compiled)
    }

    pub(crate) fn updated_typed(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
        input: TInput,
    ) -> Result<(Self, HtDeltaStats), IncrementalReasoningError> {
        let compiled = compile_typed_ht(input)?;
        self.updated_compiled(candidate, changed_clauses, kind, compiled)
    }

    pub(crate) fn updated_card_typed(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
        input: TInput,
    ) -> Result<(Self, HtDeltaStats), IncrementalReasoningError> {
        let compiled = compile_card_typed_ht(input)?;
        self.updated_compiled(candidate, changed_clauses, kind, compiled)
    }

    pub(crate) fn updated_nominal_ni_typed(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
        input: TInput,
    ) -> Result<(Self, HtDeltaStats), IncrementalReasoningError> {
        let compiled = compile_nominal_ni_typed_ht(input)?;
        self.updated_compiled(candidate, changed_clauses, kind, compiled)
    }

    fn updated_compiled(
        &self,
        candidate: &[JClause],
        changed_clauses: &[JClause],
        kind: HtChangeKind,
        compiled: CompiledHt,
    ) -> Result<(Self, HtDeltaStats), IncrementalReasoningError> {
        let layout = self.layout.wrapping_add(1);
        let side_state_changed = !self.compiled.installed_side_state_eq(&compiled);
        let effective_kind = if side_state_changed {
            // A source axiom addition or removal can expand into both additions
            // and removals in the separately installed typed state.  Until the
            // typed dependency graph records that direction exactly, rebuild
            // every probe rather than applying a monotone verdict shortcut.
            HtChangeKind::Replacement
        } else {
            kind
        };
        let resume_compatible =
            effective_kind == HtChangeKind::Addition && self.compiled.stable_prefix_of(&compiled);
        let mut anchors = compiled_anchors(&self.compiled);
        anchors.extend(compiled_anchors(&compiled));
        let mut affected = affected_concepts(
            &self.source_clauses,
            candidate,
            changed_clauses,
            &compiled.query_names(),
            &anchors,
        );
        if side_state_changed {
            affected.extend(compiled.query_names());
        }
        let mut stats = HtDeltaStats::default();
        let mut ht = compiled.instantiate()?;

        let global = update_probe(
            Some(&self.global),
            &mut ht,
            &[],
            &compiled,
            self.layout,
            layout,
            effective_kind,
            true,
            resume_compatible,
            true,
            &mut stats,
        )?;

        let mut next = IncrementalHtClassifier {
            source_clauses: candidate.to_vec(),
            compiled,
            layout,
            global,
            classes: BTreeMap::new(),
            pairs: BTreeMap::new(),
            result: IncrementalResult {
                subsumptions: BTreeMap::new(),
                inconsistent: false,
                dropped: 0,
                unresolved: Vec::new(),
            },
        };

        if !next.global.sat {
            next.result = result_from_probes(
                &next.compiled.query_names(),
                &next.global,
                &next.classes,
                &next.pairs,
            );
            finish_pair_stats(&self.result, &next.result, &mut stats);
            return Ok((next, stats));
        }

        let queries = next.compiled.query_names();
        for name in &queries {
            let id =
                next.compiled
                    .id_of(name)
                    .ok_or_else(|| IncrementalReasoningError::HtDeferred {
                        detail: format!("HT query {name} has no stable concept id"),
                    })?;
            let is_affected = affected.contains(name);
            let record = update_probe(
                self.classes.get(name),
                &mut ht,
                &[CLit::pos(id)],
                &next.compiled,
                self.layout,
                layout,
                effective_kind,
                is_affected,
                resume_compatible,
                true,
                &mut stats,
            )?;
            next.classes.insert(name.clone(), record);
        }

        let satisfiable: BTreeSet<String> = next
            .classes
            .iter()
            .filter_map(|(name, probe)| probe.sat.then_some(name.clone()))
            .collect();
        for subject in &queries {
            let Some(class_probe) = next.classes.get(subject) else {
                continue;
            };
            if !class_probe.sat {
                continue;
            }
            for object in class_probe
                .root_label
                .iter()
                .filter(|object| *object != subject && satisfiable.contains(*object))
            {
                let Some(subject_id) = next.compiled.id_of(subject) else {
                    continue;
                };
                let Some(object_id) = next.compiled.id_of(object) else {
                    continue;
                };
                let key = (subject.clone(), object.clone());
                let is_affected = affected.contains(subject) || affected.contains(object);
                let record = update_probe(
                    self.pairs.get(&key),
                    &mut ht,
                    &[CLit::pos(subject_id), CLit::neg(object_id)],
                    &next.compiled,
                    self.layout,
                    layout,
                    effective_kind,
                    is_affected,
                    resume_compatible,
                    false,
                    &mut stats,
                )?;
                next.pairs.insert(key, record);
            }
        }

        next.result = result_from_probes(&queries, &next.global, &next.classes, &next.pairs);
        finish_pair_stats(&self.result, &next.result, &mut stats);
        Ok((next, stats))
    }

    fn classify_fresh_rest(&mut self, ht: &mut Ht) -> Result<(), IncrementalReasoningError> {
        let queries = self.compiled.query_names();
        if !self.global.sat {
            self.result = result_from_probes(&queries, &self.global, &self.classes, &self.pairs);
            return Ok(());
        }

        for name in &queries {
            let id =
                self.compiled
                    .id_of(name)
                    .ok_or_else(|| IncrementalReasoningError::HtDeferred {
                        detail: format!("HT query {name} has no stable concept id"),
                    })?;
            let probe = fresh_probe(ht, &[CLit::pos(id)], &self.compiled, self.layout, true)?;
            self.classes.insert(name.clone(), probe);
        }

        let satisfiable: BTreeSet<String> = self
            .classes
            .iter()
            .filter_map(|(name, probe)| probe.sat.then_some(name.clone()))
            .collect();
        for subject in &queries {
            let Some(class_probe) = self.classes.get(subject) else {
                continue;
            };
            if !class_probe.sat {
                continue;
            }
            for object in class_probe
                .root_label
                .iter()
                .filter(|object| *object != subject && satisfiable.contains(*object))
            {
                let subject_id = self.compiled.id_of(subject).unwrap();
                let object_id = self.compiled.id_of(object).unwrap();
                let probe = fresh_probe(
                    ht,
                    &[CLit::pos(subject_id), CLit::neg(object_id)],
                    &self.compiled,
                    self.layout,
                    false,
                )?;
                self.pairs.insert((subject.clone(), object.clone()), probe);
            }
        }
        self.result = result_from_probes(&queries, &self.global, &self.classes, &self.pairs);
        Ok(())
    }
}

fn fresh_probe(
    ht: &mut Ht,
    seed: &[CLit],
    compiled: &CompiledHt,
    layout: u64,
    retain_snapshot: bool,
) -> Result<ProbeRecord, IncrementalReasoningError> {
    let (sat, snapshot) = if retain_snapshot {
        let Some(result) = ht.consistent_with_snapshot(seed) else {
            return Err(IncrementalReasoningError::HtDeferred {
                detail: "fresh HT probe reached an unsupported or incomplete boundary".into(),
            });
        };
        result
    } else {
        let Some(sat) = ht.consistent(seed) else {
            return Err(IncrementalReasoningError::HtDeferred {
                detail: "fresh HT probe reached an unsupported or incomplete boundary".into(),
            });
        };
        (sat, None)
    };
    Ok(record_from_snapshot(sat, snapshot, compiled, layout))
}

#[allow(clippy::too_many_arguments)]
fn update_probe(
    old: Option<&ProbeRecord>,
    ht: &mut Ht,
    seed: &[CLit],
    compiled: &CompiledHt,
    old_layout: u64,
    new_layout: u64,
    kind: HtChangeKind,
    affected: bool,
    resume_compatible: bool,
    retain_snapshot: bool,
    stats: &mut HtDeltaStats,
) -> Result<ProbeRecord, IncrementalReasoningError> {
    let Some(old) = old else {
        stats.rebuilt_probes += 1;
        return fresh_probe(ht, seed, compiled, new_layout, retain_snapshot);
    };

    if !affected {
        stats.reused_probes += 1;
        return Ok(old.clone());
    }

    match kind {
        HtChangeKind::Addition if !old.sat => {
            // UNSAT is monotone under axiom addition.
            stats.reused_probes += 1;
            return Ok(old.clone());
        }
        HtChangeKind::Removal if old.sat => {
            // The old model remains a model after constraints are removed.
            stats.reused_probes += 1;
            return Ok(old.clone());
        }
        HtChangeKind::Addition
            if resume_compatible && old.snapshot_layout == old_layout && old.snapshot.is_some() =>
        {
            let prior_edges = old.edge_count();
            if let Some(snapshot) =
                ht.resume_satisfiable_model(old.snapshot.as_ref().expect("checked above"))
            {
                let next_edges = snapshot.edge_count();
                stats.reused_probes += 1;
                stats.resumed_models += 1;
                stats.reused_edges += prior_edges.min(next_edges);
                stats.new_edges += next_edges.saturating_sub(prior_edges);
                return Ok(record_from_snapshot(
                    true,
                    Some(snapshot),
                    compiled,
                    new_layout,
                ));
            }
        }
        HtChangeKind::Addition | HtChangeKind::Removal | HtChangeKind::Replacement => {}
    }

    stats.rebuilt_probes += 1;
    fresh_probe(ht, seed, compiled, new_layout, retain_snapshot)
}

fn record_from_snapshot(
    sat: bool,
    snapshot: Option<HtModelSnapshot>,
    compiled: &CompiledHt,
    layout: u64,
) -> ProbeRecord {
    let root_label = snapshot
        .as_ref()
        .map(|snapshot| {
            snapshot
                .root_positive_label()
                .into_iter()
                .filter_map(|id| compiled.name_of(id).map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    ProbeRecord {
        sat,
        snapshot,
        root_label,
        snapshot_layout: layout,
    }
}

fn result_from_probes(
    queries: &[String],
    global: &ProbeRecord,
    classes: &BTreeMap<String, ProbeRecord>,
    pairs: &BTreeMap<(String, String), ProbeRecord>,
) -> IncrementalResult {
    let mut relation: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    if !global.sat {
        for query in queries {
            relation
                .entry(query.clone())
                .or_default()
                .insert("owl:Nothing".into());
        }
    } else {
        // Match the EL/CB classification contract: every queried named class is
        // present, including satisfiable leaf classes with no proper reported
        // superclass.
        for query in queries {
            relation.entry(query.clone()).or_default();
        }
        for (query, probe) in classes {
            if !probe.sat {
                relation
                    .entry(query.clone())
                    .or_default()
                    .insert("owl:Nothing".into());
            }
        }
        for ((subject, object), probe) in pairs {
            if !probe.sat {
                relation
                    .entry(subject.clone())
                    .or_default()
                    .insert(object.clone());
            }
        }
        transitive_close(&mut relation);
    }
    IncrementalResult {
        subsumptions: relation
            .into_iter()
            .map(|(subject, objects)| (subject, objects.into_iter().collect()))
            .collect(),
        inconsistent: !global.sat,
        dropped: 0,
        unresolved: Vec::new(),
    }
}

fn classify_qo_queries(
    compiled: &CompiledHt,
    queries: &[C],
) -> Result<IncrementalResult, IncrementalReasoningError> {
    let mut ht = compiled.instantiate()?;
    let Some((consistent, unsatisfiable, subsumptions)) = ht.quasi_order_classify(queries) else {
        return Err(IncrementalReasoningError::HtDeferred {
            detail: "QO incremental component reached its complete-answer-or-defer boundary".into(),
        });
    };
    let query_names: Vec<String> = queries
        .iter()
        .filter_map(|&id| compiled.name_of(id).map(str::to_string))
        .collect();
    if !consistent {
        return Ok(result_from_inconsistent_queries(&query_names));
    }
    let mut relation: BTreeMap<String, BTreeSet<String>> = query_names
        .iter()
        .cloned()
        .map(|name| (name, BTreeSet::new()))
        .collect();
    for id in unsatisfiable {
        if let Some(name) = compiled.name_of(id) {
            relation
                .entry(name.to_string())
                .or_default()
                .insert("owl:Nothing".into());
        }
    }
    for (subject, object) in subsumptions {
        if let (Some(subject), Some(object)) = (compiled.name_of(subject), compiled.name_of(object))
        {
            relation
                .entry(subject.to_string())
                .or_default()
                .insert(object.to_string());
        }
    }
    transitive_close(&mut relation);
    Ok(IncrementalResult {
        subsumptions: relation
            .into_iter()
            .map(|(subject, objects)| (subject, objects.into_iter().collect()))
            .collect(),
        inconsistent: false,
        dropped: 0,
        unresolved: Vec::new(),
    })
}

fn result_from_inconsistent_queries(queries: &[String]) -> IncrementalResult {
    IncrementalResult {
        subsumptions: queries
            .iter()
            .cloned()
            .map(|query| (query, vec!["owl:Nothing".into()]))
            .collect(),
        inconsistent: true,
        dropped: 0,
        unresolved: Vec::new(),
    }
}

fn retained_pair_count(old: &IncrementalResult, new: &IncrementalResult) -> usize {
    old.subsumptions
        .iter()
        .map(|(subject, old_supers)| {
            new.subsumptions.get(subject).map_or(0, |new_supers| {
                old_supers
                    .iter()
                    .filter(|object| new_supers.contains(object))
                    .count()
            })
        })
        .sum()
}

fn transitive_close(relation: &mut BTreeMap<String, BTreeSet<String>>) {
    loop {
        let snapshot = relation.clone();
        let mut changed = false;
        for objects in relation.values_mut() {
            let direct: Vec<String> = objects.iter().cloned().collect();
            for object in direct {
                if let Some(next) = snapshot.get(&object) {
                    for successor in next {
                        changed |= objects.insert(successor.clone());
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn finish_pair_stats(old: &IncrementalResult, new: &IncrementalResult, stats: &mut HtDeltaStats) {
    let old_pairs: BTreeSet<(String, String)> = old
        .subsumptions
        .iter()
        .flat_map(|(subject, objects)| {
            objects
                .iter()
                .map(move |object| (subject.clone(), object.clone()))
        })
        .collect();
    let new_pairs: BTreeSet<(String, String)> = new
        .subsumptions
        .iter()
        .flat_map(|(subject, objects)| {
            objects
                .iter()
                .map(move |object| (subject.clone(), object.clone()))
        })
        .collect();
    stats.reused_subsumptions = old_pairs.intersection(&new_pairs).count();
    stats.new_subsumptions = new_pairs.difference(&old_pairs).count();
}

fn compile_direct_ht(clauses: &[JClause]) -> Result<CompiledHt, IncrementalReasoningError> {
    for clause in clauses {
        if clause_is_global(clause) && clause.body.is_empty() && clause.head.is_empty() {
            // This is supported semantically (an immediate contradiction); keep
            // it. The check exists only to make the global dependency explicit.
        }
        for atom in clause.body.iter().chain(&clause.head) {
            match atom {
                JAtom::Concept { concept, term } => {
                    reject_term(term)?;
                    if concept.starts_with("__dt__") {
                        return unsupported("datatype concepts are outside direct incremental HT");
                    }
                }
                JAtom::Role {
                    role,
                    source,
                    target,
                } => {
                    reject_term(source)?;
                    reject_term(target)?;
                    if role.starts_with("__inv__")
                        || matches!(
                            role.as_str(),
                            "owl:topObjectProperty"
                                | "http://www.w3.org/2002/07/owl#topObjectProperty"
                                | "owl:bottomObjectProperty"
                                | "http://www.w3.org/2002/07/owl#bottomObjectProperty"
                        )
                    {
                        return unsupported(
                            "inverse or builtin universal roles require orchestration side data",
                        );
                    }
                }
                JAtom::Eq { left, right } => {
                    reject_term(left)?;
                    reject_term(right)?;
                }
            }
        }
        let body_roles = clause
            .body
            .iter()
            .filter(|atom| matches!(atom, JAtom::Role { .. }))
            .count();
        let head_roles = clause
            .head
            .iter()
            .filter(|atom| matches!(atom, JAtom::Role { .. }))
            .count();
        if body_roles >= 2 && head_roles != 0 {
            return unsupported(
                "role-chain/transitivity updates require the typed RBox incremental contract",
            );
        }
    }

    let named: HashSet<String> = clauses
        .iter()
        .flat_map(|clause| clause.body.iter().chain(&clause.head))
        .filter_map(|atom| match atom {
            JAtom::Concept { concept, .. } => Some(concept.clone()),
            JAtom::Role { .. } | JAtom::Eq { .. } => None,
        })
        .collect();
    let tin = cb_to_ht::convert(clauses, None, &named, &[], &[], &[], false, &[], false);
    if tin.dropped != 0 {
        return unsupported(format!(
            "HT conversion dropped {} normalized clause(s)",
            tin.dropped
        ));
    }
    if !tin.fenced.is_empty() {
        let reasons = tin
            .fenced
            .iter()
            .map(|fence| fence.reason.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        return unsupported(format!("HT conversion raised route fence(s): {reasons}"));
    }
    if tin.inverse
        || !tin.nominals.is_empty()
        || !tin.chains.is_empty()
        || !tin.transitive.is_empty()
        || !tin.native_abox.is_empty()
        || !tin.card_defs.is_empty()
    {
        return unsupported(
            "direct incremental HT admits no inverse, nominal/ABox, chain, or side-cardinality state",
        );
    }
    if tin.concepts.len() > C::MAX as usize
        || tin.roles.len() > R::MAX as usize
        || tin.queries.iter().any(|&query| query > C::MAX as usize)
    {
        return unsupported("HT compact concept/role id space overflow");
    }

    Ok(CompiledHt {
        concepts: tin.concepts,
        roles: tin.roles,
        clauses: tin.clauses,
        queries: tin.queries.into_iter().map(|id| id as C).collect(),
        number: tin.number,
        nominals: Vec::new(),
        native_abox: NativeAboxJson::default(),
        card_defs: Vec::new(),
        chains: Vec::new(),
        transitive: Vec::new(),
        inverse: false,
    })
}

/// Compile an already route-validated production HT input without discarding
/// typed side state. The caller remains responsible for constructing this
/// `TInput` through the same source projection used by the batch route.
fn compile_typed_ht(input: TInput) -> Result<CompiledHt, IncrementalReasoningError> {
    compile_typed_ht_mode(input, false)
}

/// Compile input admitted by the first-class-cardinality route. Clause-retained
/// RBox fences are metadata about an absent side-channel encoding; their exact
/// clauses remain in `input.clauses`. All other fences still fail closed.
fn compile_card_typed_ht(mut input: TInput) -> Result<CompiledHt, IncrementalReasoningError> {
    if input.card_defs.is_empty() {
        return unsupported("cardinality incremental HT requires first-class number definitions");
    }
    if input.inverse && !input.inverse_cardinality_role_separable {
        return unsupported("inverse cardinality roles lack the normalized separation certificate");
    }
    if input
        .fenced
        .iter()
        .any(|fence| !cb_to_ht::is_clause_retained_fence(&fence.reason))
    {
        return unsupported("cardinality incremental HT has an unsupported route fence");
    }
    input.fenced.clear();
    compile_typed_ht_mode(input, true)
}

fn compile_nominal_ni_typed_ht(mut input: TInput) -> Result<CompiledHt, IncrementalReasoningError> {
    if input.nominals.is_empty() || !input.number {
        return unsupported("nominal-NI incremental HT requires nominal and number state");
    }
    if input.fenced.iter().any(|fence| {
        !matches!(
            fence.reason.as_str(),
            "inverse+number(SHIQ)" | "nominal+inverse(SHOI/SHOIQ)"
        ) && !(fence.reason == "inverse-functional"
            && incremental_inverse_functional_clause_retained(&input, &fence.detail))
    }) {
        return unsupported("nominal-NI incremental HT has an unsupported route fence");
    }

    // The batch consumer reconstructs a guarded clash clause for every
    // negative native role assertion not already present in the converted
    // TBox. Carry the same semantics into retained probes before clearing the
    // transport-only negative assertion list.
    for &(role, source, target) in &input.native_abox.negative_role_assertions {
        let source_proxy = input
            .native_abox
            .individuals
            .get(source)
            .and_then(|individual| individual.proxies.first())
            .copied()
            .ok_or_else(|| IncrementalReasoningError::HtDeferred {
                detail: "nominal-NI negative role source has no proxy".into(),
            })?;
        let target_proxy = input
            .native_abox
            .individuals
            .get(target)
            .and_then(|individual| individual.proxies.first())
            .copied()
            .ok_or_else(|| IncrementalReasoningError::HtDeferred {
                detail: "nominal-NI negative role target has no proxy".into(),
            })?;
        if role >= input.roles.len()
            || source_proxy >= input.concepts.len()
            || target_proxy >= input.concepts.len()
        {
            return unsupported("nominal-NI negative role assertion id overflow");
        }
        let clash = HtClause {
            body: vec![
                HAtom::Concept {
                    neg: false,
                    c: source_proxy,
                    t: 0,
                },
                HAtom::Role {
                    r: role,
                    s: 0,
                    t: 1,
                },
                HAtom::Concept {
                    neg: false,
                    c: target_proxy,
                    t: 1,
                },
            ],
            head: Vec::new(),
        };
        if !input.clauses.contains(&clash) {
            input.clauses.push(clash);
        }
    }
    input.native_abox.negative_role_assertions.clear();
    input.fenced.clear();
    compile_typed_ht_mode(input, true)
}

fn incremental_inverse_functional_clause_retained(input: &TInput, role_name: &str) -> bool {
    let Some(role) = input.roles.iter().position(|name| name == role_name) else {
        return false;
    };
    input.clauses.iter().any(|clause| {
        clause.head.iter().any(|head| {
            let HAtom::Eq { s: left, t: right } = head else {
                return false;
            };
            clause.body.iter().any(|first| {
                let HAtom::Role {
                    r: first_role,
                    s: first_source,
                    t: first_target,
                } = first
                else {
                    return false;
                };
                *first_role == role
                    && clause.body.iter().any(|second| {
                        matches!(
                            second,
                            HAtom::Role {
                                r: second_role,
                                s: second_source,
                                t: second_target,
                            } if *second_role == role
                                && first_source == left
                                && second_source == right
                                && first_target == second_target
                        )
                    })
            })
        })
    })
}

fn compile_typed_ht_mode(
    input: TInput,
    allow_inverse: bool,
) -> Result<CompiledHt, IncrementalReasoningError> {
    if input.dropped != 0 {
        return unsupported(format!(
            "typed HT conversion dropped {} normalized clause(s)",
            input.dropped
        ));
    }
    if !input.fenced.is_empty() {
        let reasons = input
            .fenced
            .iter()
            .map(|fence| fence.reason.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        return unsupported(format!(
            "typed HT conversion raised route fence(s): {reasons}"
        ));
    }
    // The ordinary retained Ht probes do not implement the QO/SHIQ publication
    // guards. Those automatic variants need their own checked-state adapter.
    if input.inverse && !allow_inverse {
        return unsupported("typed incremental HT does not yet admit inverse-role publication");
    }
    if !input.native_abox.negative_role_assertions.is_empty() {
        return unsupported("typed incremental HT has no negative native-ABox role state");
    }
    if !input.native_abox.is_empty() && !input.native_abox.complete {
        return unsupported("typed incremental HT requires a complete native ABox");
    }
    if input.concepts.len() > C::MAX as usize || input.roles.len() > R::MAX as usize {
        return unsupported("typed HT compact concept/role id space overflow");
    }

    let queries = compact_concepts(&input.queries)?;
    let nominals = compact_concepts(&input.nominals)?;
    let chains = input
        .chains
        .iter()
        .map(|&(first, second, head)| {
            Ok((
                compact_role(first as usize)?,
                compact_role(second as usize)?,
                compact_role(head as usize)?,
            ))
        })
        .collect::<Result<Vec<_>, IncrementalReasoningError>>()?;
    let transitive = input
        .transitive
        .iter()
        .map(|&role| compact_role(role as usize))
        .collect::<Result<Vec<_>, IncrementalReasoningError>>()?;

    // Validate every typed id before a probe can mutate an Ht graph.
    for individual in &input.native_abox.individuals {
        let _ = compact_concepts(&individual.proxies)?;
        let _ = compact_concepts(&individual.assertions)?;
    }
    for &(role, source, target) in &input.native_abox.role_assertions {
        let _ = compact_role(role)?;
        if source >= input.native_abox.individuals.len()
            || target >= input.native_abox.individuals.len()
        {
            return unsupported("typed HT native-ABox individual id overflow");
        }
    }
    for &(left, right) in &input.native_abox.different {
        if left >= input.native_abox.individuals.len()
            || right >= input.native_abox.individuals.len()
        {
            return unsupported("typed HT native-ABox inequality id overflow");
        }
    }
    for definition in &input.card_defs {
        let _ = compact_concept(definition.marker)?;
        let _ = compact_role(definition.role)?;
        let _ = compact_concept(definition.filler)?;
    }

    Ok(CompiledHt {
        concepts: input.concepts,
        roles: input.roles,
        clauses: input.clauses,
        queries,
        number: input.number,
        nominals,
        native_abox: input.native_abox,
        card_defs: input.card_defs,
        chains,
        transitive,
        inverse: input.inverse,
    })
}

fn compact_concepts(ids: &[usize]) -> Result<Vec<C>, IncrementalReasoningError> {
    ids.iter().map(|&id| compact_concept(id)).collect()
}

fn compact_concept(id: usize) -> Result<C, IncrementalReasoningError> {
    C::try_from(id).map_err(|_| IncrementalReasoningError::HtDeferred {
        detail: "HT concept id overflow".into(),
    })
}

fn compact_role(id: usize) -> Result<R, IncrementalReasoningError> {
    R::try_from(id).map_err(|_| IncrementalReasoningError::HtDeferred {
        detail: "HT role id overflow".into(),
    })
}

fn atom_of(atom: &HAtom) -> Result<Atom, IncrementalReasoningError> {
    let concept = |id: usize| {
        C::try_from(id).map_err(|_| IncrementalReasoningError::HtDeferred {
            detail: "HT concept id overflow".into(),
        })
    };
    let role = |id: usize| {
        R::try_from(id).map_err(|_| IncrementalReasoningError::HtDeferred {
            detail: "HT role id overflow".into(),
        })
    };
    let var = |id: usize| {
        u32::try_from(id).map_err(|_| IncrementalReasoningError::HtDeferred {
            detail: "HT variable id overflow".into(),
        })
    };
    match atom {
        HAtom::Concept { neg, c, t } => Ok(Atom::Concept {
            lit: CLit {
                neg: *neg,
                c: concept(*c)?,
            },
            t: var(*t)?,
        }),
        HAtom::Role { r, s, t } => Ok(Atom::Role {
            r: role(*r)?,
            s: var(*s)?,
            t: var(*t)?,
        }),
        HAtom::Eq { s, t } => Ok(Atom::Eq {
            s: var(*s)?,
            t: var(*t)?,
        }),
        HAtom::Exist { r, neg, c, t } => Ok(Atom::Exists {
            r: role(*r)?,
            fil: CLit {
                neg: *neg,
                c: concept(*c)?,
            },
            t: var(*t)?,
        }),
    }
}

fn reject_term(term: &JTerm) -> Result<(), IncrementalReasoningError> {
    match term {
        JTerm::Var { .. } => Ok(()),
        JTerm::Fun { arg, .. } => reject_term(arg),
        JTerm::Ind { .. } | JTerm::Aux { .. } => {
            unsupported("ground individuals and auxiliary constants require typed HT side state")
        }
    }
}

fn unsupported<T>(detail: impl Into<String>) -> Result<T, IncrementalReasoningError> {
    Err(IncrementalReasoningError::RequestedBackendUnsupported {
        backend: crate::incremental::IncrementalBackend::Ht,
        detail: detail.into(),
    })
}

fn is_top(name: &str) -> bool {
    matches!(
        name,
        "owl:Thing" | "http://www.w3.org/2002/07/owl#Thing" | "\u{22a4}"
    )
}

fn clause_is_global(clause: &JClause) -> bool {
    clause.body.is_empty()
        || clause
            .body
            .iter()
            .any(|atom| matches!(atom, JAtom::Concept { concept, .. } if is_top(concept)))
}

/// The clause constrains elements that are in no class of its body: it has no
/// body, or only roles, equalities and `owl:Thing` there.
fn clause_binds_without_a_class(clause: &JClause) -> bool {
    !clause
        .body
        .iter()
        .any(|atom| matches!(atom, JAtom::Concept { concept, .. } if !is_top(concept)))
}

/// Names that a typed input uses outside its clauses and that cannot be assumed
/// empty: classes of individuals, nominals, domains and ranges, counted classes.
fn typed_anchors<'a>(
    concepts: &[String],
    ids: impl IntoIterator<Item = &'a usize>,
) -> BTreeSet<String> {
    ids.into_iter()
        .filter_map(|id| concepts.get(*id).cloned())
        .collect()
}

fn input_anchors(input: &TInput) -> BTreeSet<String> {
    let mut ids: Vec<usize> = input.nominals.to_vec();
    ids.extend(input.role_domains.iter().chain(&input.role_ranges).map(|(_, id)| *id));
    for individual in &input.native_abox.individuals {
        ids.extend(individual.proxies.iter().chain(&individual.assertions));
    }
    for card in &input.card_defs {
        ids.extend([card.marker, card.filler]);
    }
    for pair in &input.cardinality_exact_pairs {
        ids.extend([pair.maximum, pair.minimum]);
    }
    typed_anchors(&input.concepts, &ids)
}

fn compiled_anchors(compiled: &CompiledHt) -> BTreeSet<String> {
    let mut ids: Vec<usize> = compiled.nominals.iter().map(|id| *id as usize).collect();
    for individual in &compiled.native_abox.individuals {
        ids.extend(individual.proxies.iter().chain(&individual.assertions));
    }
    for card in &compiled.card_defs {
        ids.extend([card.marker, card.filler]);
    }
    typed_anchors(&compiled.concepts, &ids)
}

/// Classes whose rows an edit can change. A class outside the result keeps its
/// row: every model of one revision becomes a model of the other when all
/// classes the walk reached are made empty, provided that each reached clause
/// has a class in its body (then the clause holds trivially) and no reached
/// class is an `anchor`. If either fails, every row is recomputed.
fn affected_concepts(
    old: &[JClause],
    new: &[JClause],
    changed: &[JClause],
    all_queries: &[String],
    anchors: &BTreeSet<String>,
) -> BTreeSet<String> {
    if changed.iter().any(clause_is_global) {
        return all_queries.iter().cloned().collect();
    }
    let changed_symbols: Vec<Symbol> = changed.iter().flat_map(clause_symbols).collect();
    // A role-bearing normalized change can alter every restriction using that
    // role (and its RBox closure), so retain the deliberately global fallback.
    // For concept-only changes, role names are operators rather than taxonomy
    // vertices: treating a shared role as an undirected connector merges every
    // unrelated filler component in ontologies such as a mirror projection.
    if changed_symbols
        .iter()
        .any(|symbol| matches!(symbol, Symbol::Role(_)))
    {
        return all_queries.iter().cloned().collect();
    }
    let seeds: BTreeSet<String> = changed_symbols
        .into_iter()
        .map(|symbol| symbol.key())
        .collect();
    if seeds.is_empty() {
        return all_queries.iter().cloned().collect();
    }

    let mut affected = BTreeSet::new();
    for clauses in [old, new] {
        let graph = dependency_graph(clauses);
        let mut queue: VecDeque<String> = seeds.iter().cloned().collect();
        let mut seen = HashSet::new();
        while let Some(symbol) = queue.pop_front() {
            if !seen.insert(symbol.clone()) {
                continue;
            }
            if let Some(concept) = symbol.strip_prefix("c\0") {
                affected.insert(concept.to_string());
            }
            if let Some(neighbours) = graph.get(&symbol) {
                queue.extend(neighbours.iter().cloned());
            }
        }
        if clauses.iter().any(|clause| {
            clause_binds_without_a_class(clause)
                && clause_symbols(clause)
                    .iter()
                    .any(|symbol| seen.contains(&symbol.key()))
        }) {
            return all_queries.iter().cloned().collect();
        }
    }
    if affected.iter().any(|name| anchors.contains(name)) {
        return all_queries.iter().cloned().collect();
    }
    affected
}

#[derive(Clone)]
enum Symbol {
    Concept(String),
    Role(String),
    Function(String),
}

impl Symbol {
    fn key(&self) -> String {
        match self {
            Symbol::Concept(name) => format!("c\0{name}"),
            Symbol::Role(name) => format!("r\0{name}"),
            Symbol::Function(name) => format!("f\0{name}"),
        }
    }
}

fn dependency_graph(clauses: &[JClause]) -> HashMap<String, BTreeSet<String>> {
    let mut graph: HashMap<String, BTreeSet<String>> = HashMap::new();
    for clause in clauses {
        let symbols: Vec<String> = clause_symbols(clause)
            .into_iter()
            .filter(|symbol| !matches!(symbol, Symbol::Role(_)))
            .map(|symbol| symbol.key())
            .collect();
        for symbol in &symbols {
            graph.entry(symbol.clone()).or_default();
        }
        if let Some(first) = symbols.first() {
            for symbol in symbols.iter().skip(1) {
                graph
                    .entry(first.clone())
                    .or_default()
                    .insert(symbol.clone());
                graph
                    .entry(symbol.clone())
                    .or_default()
                    .insert(first.clone());
            }
        }
    }
    graph
}

fn clause_symbols(clause: &JClause) -> Vec<Symbol> {
    let mut symbols = Vec::new();
    for atom in clause.body.iter().chain(&clause.head) {
        match atom {
            JAtom::Concept { concept, term } => {
                symbols.push(Symbol::Concept(concept.clone()));
                term_symbols(term, &mut symbols);
            }
            JAtom::Role {
                role,
                source,
                target,
            } => {
                symbols.push(Symbol::Role(role.clone()));
                term_symbols(source, &mut symbols);
                term_symbols(target, &mut symbols);
            }
            JAtom::Eq { left, right } => {
                term_symbols(left, &mut symbols);
                term_symbols(right, &mut symbols);
            }
        }
    }
    let mut seen = HashSet::new();
    symbols.retain(|symbol| seen.insert(symbol.key()));
    symbols
}

fn term_symbols(term: &JTerm, symbols: &mut Vec<Symbol>) {
    if let JTerm::Fun { function, arg } = term {
        symbols.push(Symbol::Function(function.clone()));
        term_symbols(arg, symbols);
    }
}

#[cfg(test)]
mod typed_tests {
    use super::*;
    use crate::orchestrate::cb_to_ht::{NativeIndividualJson, TInput};

    #[test]
    fn compact_side_fingerprint_is_byte_identical_for_all_retained_fields() {
        let _test_env = crate::test_env::write();
        let populated = serde_json::json!({
            "rule_data_roles": [true,false],
            "rule_source_classes": {"source":"Ontology()","concept_iris":["urn:A",null]},
            "rule_source_abox": {"source":"Ontology()","object_properties":"roles", "data_axioms":"data",
                "rules":"rules", "concept_iris":["urn:A"],"role_iris":["urn:r"],"nominal_iris":["urn:i"]},
            "concepts":["A","B"],"roles":["r"],"dropped":1,
            "fenced":[{"reason":"test","detail":"retained"}],"inverse":true,"number":true,
            "inverse_cardinality_role_separable":true,"nominals":[0],
            "nominal_abox":{"complete":true,"same":[["i","j"]],"different":[["i","k"]]},
            "native_abox":{"complete":true,"individuals":[{"proxies":[0],"assertions":[1]}],
                "different":[[0,1]],"role_assertions":[[0,0,1]],"negative_role_assertions":[[0,1,0]]},
            "card_defs":[{"marker":0,"min":true,"n":2,"role":0,"filler":1,"exact":true}],
            "cardinality_exact_pairs":[{"maximum":0,"minimum":1}],"cardinality_projection_complete":true,
            "chains":[[0,0,0]],"transitive":[0],"role_domains":[[0,0]],"role_ranges":[[0,1]]
        });
        let check = |value| {
            let input:TInput=serde_json::from_value(value).unwrap();
            assert_eq!(bridge_side_fingerprint(&input).unwrap(),legacy_bridge_side_fingerprint(&input).unwrap());
        };
        check(serde_json::json!({}));
        check(populated.clone());
        for (key,value) in populated.as_object().unwrap() {
            let mut only=serde_json::Map::new();only.insert(key.clone(),value.clone());
            check(serde_json::Value::Object(only));
            let mut without=populated.as_object().unwrap().clone();without.remove(key);
            check(serde_json::Value::Object(without));
        }
        // Some(empty) remains distinct from absent optional source evidence.
        check(serde_json::json!({"rule_data_roles":[]}));
    }

    #[test]
    fn compact_side_fingerprint_optional_frozen_input_probe() {
        let _test_env = crate::test_env::write();
        let Some(path)=std::env::var_os("KM_SIDE_KEY_INPUT") else { return; };
        let input:TInput=serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let mut rows=Vec::new();
        for repetition in 0..8 {
            let mut answers=Vec::new();
            for compact in if repetition%2==0 { [false,true] } else { [true,false] } {
                let start=std::time::Instant::now();
                let bytes=if compact { bridge_side_fingerprint(&input) } else { legacy_bridge_side_fingerprint(&input) }.unwrap();
                rows.push(serde_json::json!({"repetition":repetition,"compact":compact,"elapsed_s":start.elapsed().as_secs_f64(),"bytes":bytes.len()}));
                answers.push(bytes);
            }
            assert_eq!(answers[0],answers[1]);
        }
        let output=std::env::var_os("KM_SIDE_KEY_OUTPUT").expect("fingerprint probe output");
        std::fs::write(output,serde_json::to_vec(&rows).unwrap()).unwrap();
    }

    #[test]
    fn source_side_key_ignores_reindexing_but_retains_constraint_meaning() {
        let _test_env = crate::test_env::write();
        let old=TInput { concepts: vec!["A".into(),"B".into(),"Q_old".into()],
            roles: vec!["r".into(),"s".into()], queries: vec![0,1], inverse:true,
            chains:vec![(0,1,0)], transitive:vec![0], role_domains:vec![(0,0)],
            role_ranges:vec![(1,1)], ..Default::default() };
        let new=TInput { concepts:vec!["Q_new".into(),"B".into(),"A".into()],
            roles:vec!["s".into(),"r".into()],queries:vec![2,1],inverse:true,
            chains:vec![(1,0,1)],transitive:vec![1],role_domains:vec![(1,2)],
            role_ranges:vec![(0,1)],..Default::default() };
        let key=positive_source_side_fingerprint(&old).unwrap();
        assert_eq!(Some(key.clone()),positive_source_side_fingerprint(&new));
        assert_ne!(bridge_side_fingerprint(&old).unwrap(),bridge_side_fingerprint(&new).unwrap());
        let mut changed=new.clone(); changed.role_domains[0].1=1;
        assert_ne!(Some(key.clone()),positive_source_side_fingerprint(&changed));
        let mut changed=new.clone(); changed.chains[0]=(0,1,1);
        assert_ne!(Some(key.clone()),positive_source_side_fingerprint(&changed));
        let mut changed=new.clone(); changed.inverse=false;
        assert_ne!(Some(key.clone()),positive_source_side_fingerprint(&changed));
        for bad in 0..7 {
            let mut changed=new.clone();
            match bad {
                0 => changed.role_domains[0].1=0, // private definer endpoint
                1 => changed.chains[0].0=99,
                2 => changed.number=true,
                3 => changed.rule_data_roles=Some(vec![]),
                4 => changed.native_abox.complete=true,
                5 => changed.dropped=1,
                _ => changed.concepts.push("A".into()),
            }
            assert!(positive_source_side_fingerprint(&changed).is_none(),"guard {bad}");
        }
    }

    #[test]
    fn source_side_key_optional_frozen_input_probe() {
        let _test_env = crate::test_env::write();
        let Some(old_path)=std::env::var_os("KM_SOURCE_ACTIVATION_OLD") else { return; };
        let new_path=std::env::var_os("KM_SOURCE_ACTIVATION_NEW").expect("paired source probe");
        let read=|path| serde_json::from_slice::<TInput>(&std::fs::read(path).unwrap()).unwrap();
        let old=read(old_path); let new=read(new_path);
        let old_key=positive_source_side_fingerprint(&old).expect("supported old typed state");
        let new_key=positive_source_side_fingerprint(&new).expect("supported new typed state");
        assert_eq!(old_key,new_key);
        eprintln!("source-side-key name_resolved_equal=true raw_equal={} bytes={}",
            bridge_side_fingerprint(&old).unwrap()==bridge_side_fingerprint(&new).unwrap(),old_key.len());
    }

    fn concept_clause(body: usize, head: usize) -> HtClause {
        HtClause {
            body: vec![HAtom::Concept {
                neg: false,
                c: body,
                t: 0,
            }],
            head: vec![HAtom::Concept {
                neg: false,
                c: head,
                t: 0,
            }],
        }
    }

    fn source_clause(body: &str, head: &str) -> JClause {
        let term = JTerm::Var { name: "x".into() };
        JClause {
            body: vec![JAtom::Concept {
                concept: body.into(),
                term: term.clone(),
            }],
            head: vec![JAtom::Concept {
                concept: head.into(),
                term,
            }],
        }
    }

    fn restriction_clause(role: &str, filler: &str, proxy: &str) -> JClause {
        JClause {
            body: vec![
                JAtom::Role {
                    role: role.into(),
                    source: JTerm::Var { name: "x".into() },
                    target: JTerm::Var { name: "y".into() },
                },
                JAtom::Concept {
                    concept: filler.into(),
                    term: JTerm::Var { name: "y".into() },
                },
            ],
            head: vec![JAtom::Concept {
                concept: proxy.into(),
                term: JTerm::Var { name: "x".into() },
            }],
        }
    }

    #[test]
    fn concept_delta_does_not_join_fillers_through_a_shared_role() {
        let _test_env = crate::test_env::write();
        let restrictions = vec![
            restriction_clause("r", "F", "PF"),
            restriction_clause("r", "G", "PG"),
        ];
        let changed = source_clause("F", "Z");
        let mut candidate = restrictions.clone();
        candidate.push(changed.clone());
        let queries = ["F", "PF", "G", "PG", "Z"]
            .into_iter()
            .map(str::to_string)
            .collect::<Vec<_>>();
        let affected = affected_concepts(&restrictions, &candidate, &[changed], &queries, &BTreeSet::new());
        assert!(affected.contains("F"));
        assert!(affected.contains("PF"));
        assert!(affected.contains("Z"));
        assert!(!affected.contains("G"));
        assert!(!affected.contains("PG"));

        let role_change = restriction_clause("r", "F", "PF");
        assert_eq!(
            affected_concepts(&restrictions, &candidate, &[role_change], &queries, &BTreeSet::new()),
            queries.into_iter().collect()
        );
    }

    fn native_input(extra: bool) -> TInput {
        let mut input = TInput {
            concepts: vec!["A".into(), "B".into(), "__nom__a".into()],
            roles: vec![],
            clauses: vec![concept_clause(0, 1)],
            queries: vec![0, 1],
            nominals: vec![2],
            native_abox: NativeAboxJson {
                complete: true,
                individuals: vec![NativeIndividualJson {
                    proxies: vec![2],
                    assertions: vec![0],
                    rule_non_bindable: false,
                }],
                ..NativeAboxJson::default()
            },
            ..TInput::default()
        };
        if extra {
            input.concepts.extend(["X".into(), "Y".into()]);
            input.clauses.push(concept_clause(3, 4));
            input.queries.extend([3, 4]);
        }
        input
    }

    fn qo_input(extra: bool) -> TInput {
        let mut input = TInput {
            concepts: vec!["A".into(), "B".into(), "X".into(), "Y".into()],
            roles: vec!["r".into(), "s".into()],
            clauses: vec![
                concept_clause(0, 1),
                HtClause {
                    body: vec![HAtom::Role { r: 0, s: 0, t: 1 }],
                    head: vec![HAtom::Role { r: 1, s: 1, t: 0 }],
                },
                HtClause {
                    body: vec![HAtom::Role { r: 1, s: 0, t: 1 }],
                    head: vec![HAtom::Role { r: 0, s: 1, t: 0 }],
                },
            ],
            queries: vec![0, 1, 2, 3],
            inverse: true,
            ..TInput::default()
        };
        if extra {
            input.clauses.push(concept_clause(2, 3));
        }
        input
    }

    fn cardinality_input(extra: bool) -> TInput {
        let mut input = TInput {
            concepts: vec![
                "A".into(),
                "B".into(),
                "Min2".into(),
                "Max1".into(),
                "X".into(),
                "Y".into(),
            ],
            roles: vec!["r".into()],
            clauses: vec![concept_clause(0, 2), concept_clause(0, 3)],
            queries: vec![0, 1, 4, 5],
            number: true,
            card_defs: vec![
                CardDefJson {
                    marker: 2,
                    min: true,
                    n: 2,
                    role: 0,
                    filler: 1,
                    exact: true,
                },
                CardDefJson {
                    marker: 3,
                    min: false,
                    n: 1,
                    role: 0,
                    filler: 1,
                    exact: true,
                },
            ],
            ..TInput::default()
        };
        if extra {
            input.clauses.push(concept_clause(4, 5));
        }
        input
    }

    fn bridge_input(extra: bool) -> TInput {
        let mut input = TInput {
            concepts: vec!["A".into(), "B".into(), "C".into(), "X".into(), "Y".into()],
            clauses: vec![concept_clause(0, 1), concept_clause(3, 4)],
            queries: vec![0, 1, 2, 3, 4],
            ..TInput::default()
        };
        if extra {
            input.clauses.push(concept_clause(1, 2));
        }
        input
    }

    #[test]
    fn typed_native_abox_is_installed_and_classified() {
        let _test_env = crate::test_env::write();
        let classifier =
            IncrementalHtClassifier::new_typed(&[source_clause("A", "B")], native_input(false))
                .unwrap();
        let result = classifier.result();
        assert!(!result.inconsistent);
        assert!(result
            .subsumptions
            .get("A")
            .is_some_and(|supers| supers.iter().any(|name| name == "B")));
    }

    #[test]
    fn typed_disconnected_addition_reuses_existing_probes() {
        let _test_env = crate::test_env::write();
        let before = vec![source_clause("A", "B")];
        let classifier = IncrementalHtClassifier::new_typed(&before, native_input(false)).unwrap();
        let added = source_clause("X", "Y");
        let mut after = before;
        after.push(added.clone());
        let (_, stats) = classifier
            .updated_typed(&after, &[added], HtChangeKind::Addition, native_input(true))
            .unwrap();
        assert!(stats.reused_probes > 0);
    }

    #[test]
    fn typed_side_state_change_rebuilds_clause_independent_probes() {
        let _test_env = crate::test_env::write();
        let clauses = vec![source_clause("A", "B")];
        let classifier = IncrementalHtClassifier::new_typed(&clauses, native_input(false)).unwrap();
        let mut changed = native_input(false);
        changed.native_abox.individuals[0].assertions = vec![1];

        let (_, stats) = classifier
            .updated_typed(&clauses, &[], HtChangeKind::Addition, changed)
            .unwrap();

        assert_eq!(stats.reused_probes, 0);
        assert!(stats.rebuilt_probes >= 3);
    }

    #[test]
    fn typed_cardinality_state_reasons_and_reuses_disconnected_probes() {
        let _test_env = crate::test_env::write();
        let before = vec![source_clause("A", "Min2"), source_clause("A", "Max1")];
        let classifier =
            IncrementalHtClassifier::new_typed(&before, cardinality_input(false)).unwrap();
        assert!(classifier
            .result()
            .subsumptions
            .get("A")
            .is_some_and(|supers| supers.iter().any(|name| name == "owl:Nothing")));

        let added = source_clause("X", "Y");
        let mut after = before;
        after.push(added.clone());
        let (next, stats) = classifier
            .updated_typed(
                &after,
                &[added],
                HtChangeKind::Addition,
                cardinality_input(true),
            )
            .unwrap();
        let fresh = IncrementalHtClassifier::new_typed(&after, cardinality_input(true)).unwrap();
        assert_eq!(next.result(), fresh.result());
        assert!(stats.reused_probes > 0);
        assert!(next
            .result()
            .subsumptions
            .get("X")
            .is_some_and(|supers| supers.iter().any(|name| name == "Y")));

        let base = vec![source_clause("A", "Min2"), source_clause("A", "Max1")];
        let removed = source_clause("X", "Y");
        let (restored, removal_stats) = next
            .updated_typed(
                &base,
                &[removed],
                HtChangeKind::Removal,
                cardinality_input(false),
            )
            .unwrap();
        let fresh_base =
            IncrementalHtClassifier::new_typed(&base, cardinality_input(false)).unwrap();
        assert_eq!(restored.result(), fresh_base.result());
        assert!(removal_stats.reused_probes > 0);
    }

    #[test]
    fn qo_disconnected_addition_reuses_unaffected_taxonomy_queries() {
        let _test_env = crate::test_env::write();
        let before = vec![source_clause("A", "B")];
        let classifier = IncrementalQoClassifier::new_typed(&before, qo_input(false)).unwrap();
        let added = source_clause("X", "Y");
        let mut after = before;
        after.push(added.clone());
        let (next, stats) = classifier
            .updated_typed(&after, &[added], HtChangeKind::Addition, qo_input(true))
            .unwrap();
        let fresh_after = IncrementalQoClassifier::new_typed(&after, qo_input(true)).unwrap();
        assert_eq!(next.result(), fresh_after.result());
        assert!(stats.reused_queries >= 2);
        assert!(stats.rebuilt_queries >= 2);
        assert!(next
            .result()
            .subsumptions
            .get("X")
            .is_some_and(|supers| supers.iter().any(|name| name == "Y")));

        let removed = source_clause("X", "Y");
        let base = vec![source_clause("A", "B")];
        let (restored, removal_stats) = next
            .updated_typed(&base, &[removed], HtChangeKind::Removal, qo_input(false))
            .unwrap();
        let fresh_base = IncrementalQoClassifier::new_typed(&base, qo_input(false)).unwrap();
        assert_eq!(restored.result(), fresh_base.result());
        assert!(removal_stats.reused_queries >= 2);
        assert!(!restored
            .result()
            .subsumptions
            .get("X")
            .is_some_and(|supers| supers.iter().any(|name| name == "Y")));
    }

    #[test]
    fn bridge_disconnected_changes_reuse_unaffected_subject_rows() {
        let _test_env = crate::test_env::write();
        let before = vec![source_clause("A", "B"), source_clause("X", "Y")];
        let classifier =
            IncrementalBridgeClassifier::new_typed(&before, bridge_input(false)).unwrap();
        let added = source_clause("B", "C");
        let mut after = before.clone();
        after.push(added.clone());
        let (next, addition_stats) = classifier
            .updated_typed(
                &after,
                &[added.clone()],
                HtChangeKind::Addition,
                bridge_input(true),
            )
            .unwrap();
        let fresh = IncrementalBridgeClassifier::new_typed(&after, bridge_input(true)).unwrap();
        assert_eq!(next.result(), fresh.result());
        assert!(addition_stats.reused_queries >= 2);
        assert!(addition_stats.rebuilt_queries >= 3);
        assert!(next
            .result()
            .subsumptions
            .get("A")
            .is_some_and(|supers| supers.iter().any(|name| name == "C")));

        let (restored, removal_stats) = next
            .updated_typed(
                &before,
                &[added],
                HtChangeKind::Removal,
                bridge_input(false),
            )
            .unwrap();
        let fresh_before =
            IncrementalBridgeClassifier::new_typed(&before, bridge_input(false)).unwrap();
        assert_eq!(restored.result(), fresh_before.result());
        assert!(removal_stats.reused_queries >= 2);
    }

    #[test]
    fn bridge_concept_replacement_reuses_a_disconnected_subject_component() {
        let _test_env = crate::test_env::write();
        let before = vec![source_clause("A", "B"), source_clause("X", "Y")];
        let classifier =
            IncrementalBridgeClassifier::new_typed(&before, bridge_input(false)).unwrap();
        let removed = source_clause("A", "B");
        let added = source_clause("B", "C");
        let after = vec![added.clone(), source_clause("X", "Y")];
        let mut input = bridge_input(false);
        input.clauses = vec![concept_clause(1, 2), concept_clause(3, 4)];

        let (next, stats) = classifier
            .updated_typed(
                &after,
                &[removed, added],
                HtChangeKind::Replacement,
                input.clone(),
            )
            .unwrap();
        let fresh = IncrementalBridgeClassifier::new_typed(&after, input).unwrap();

        assert_eq!(next.result(), fresh.result());
        assert!(stats.reused_queries >= 2);
        assert!(stats.rebuilt_queries >= 3);
    }

    #[test]
    fn exact_bridge_seed_preserves_rows_and_supports_subject_delta() {
        let _test_env = crate::test_env::write();
        let before = vec![source_clause("A", "B"), source_clause("X", "Y")];
        let exact = IncrementalBridgeClassifier::new_typed(&before, bridge_input(false)).unwrap();
        let seeded = IncrementalBridgeClassifier::from_exact_result(
            &before,
            bridge_input(false),
            exact.result(),
        )
        .unwrap();
        assert_eq!(seeded.result(), exact.result());

        let added = source_clause("B", "C");
        let mut after = before;
        after.push(added.clone());
        let (next, stats) = seeded
            .updated_typed(&after, &[added], HtChangeKind::Addition, bridge_input(true))
            .unwrap();
        let fresh = IncrementalBridgeClassifier::new_typed(&after, bridge_input(true)).unwrap();
        assert_eq!(next.result(), fresh.result());
        assert!(stats.reused_queries >= 2);
        assert!(stats.rebuilt_queries >= 3);
    }

    #[test]
    fn incomplete_or_negative_native_abox_fails_closed() {
        let _test_env = crate::test_env::write();
        let clauses = [source_clause("A", "B")];
        let mut incomplete = native_input(false);
        incomplete.native_abox.complete = false;
        assert!(IncrementalHtClassifier::new_typed(&clauses, incomplete).is_err());

        let mut negative = native_input(false);
        negative
            .native_abox
            .negative_role_assertions
            .push((0, 0, 0));
        assert!(IncrementalHtClassifier::new_typed(&clauses, negative).is_err());
    }

    #[test]
    fn direct_ht_rejects_dt_and_inv_with_slashes_while_allowing_user_names() {
        let _test_env = crate::test_env::read();
        // Internal datatype and inverse-role markers whose text contains `/` or `#`
        // must still be rejected by `compile_direct_ht`.
        for internal_dt in [
            "__dt__val__\"1/3\"^^owl:rational",
            "__dt__c__DatatypeRestriction(<http://www.w3.org/2002/07/owl#real> xsd:minInclusive \"0\"^^xsd:integer)",
        ] {
            let clause = source_clause("A", internal_dt);
            assert!(
                compile_direct_ht(&[clause]).is_err(),
                "must reject internal datatype concept {internal_dt}"
            );
        }
        let inv_with_slash = JClause {
            body: vec![JAtom::Role {
                role: "__inv__a/r".into(),
                source: JTerm::Var { name: "x".into() },
                target: JTerm::Var { name: "y".into() },
            }],
            head: vec![JAtom::Concept {
                concept: "B".into(),
                term: JTerm::Var { name: "x".into() },
            }],
        };
        assert!(
            compile_direct_ht(&[inv_with_slash]).is_err(),
            "must reject internal inverse role containing `/`"
        );

        // User classes and roles containing `/__dt__`, `/__inv__`, `/topObjectProperty`
        // are ordinary user symbols and must compile cleanly.
        let user_clause = JClause {
            body: vec![
                JAtom::Concept {
                    concept: "a/__dt__Bar".into(),
                    term: JTerm::Var { name: "x".into() },
                },
                JAtom::Role {
                    role: "a/__inv__r".into(),
                    source: JTerm::Var { name: "x".into() },
                    target: JTerm::Var { name: "y".into() },
                },
            ],
            head: vec![JAtom::Concept {
                concept: "a/__Foo".into(),
                term: JTerm::Var { name: "x".into() },
            }],
        };
        assert!(
            compile_direct_ht(&[user_clause]).is_ok(),
            "must accept user classes/roles containing `/__dt__` or `/__inv__`"
        );
    }
}
