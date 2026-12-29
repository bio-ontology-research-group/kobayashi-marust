//! Stateful incremental classification over complete OWL Functional Syntax.
//!
//! This is the source-level transport used by OWLAPI clients.  Unlike the
//! lower-level `incremental` command, every transaction re-runs the complete
//! frontend and therefore cannot silently lose RBox, cardinality, rule, ABox,
//! profile, or IRI-mapping side state.  Routes whose complete state is already
//! represented by normalized clauses reuse [`IncrementalClassifier`].  Other
//! routes take an explicit exact-rebuild fallback until their typed retained
//! adapters are connected to this same protocol.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::io::{BufRead, Write};

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::frontend::FrontendResult;
use crate::incremental::{ChangeStrategy, ClauseId, IncrementalChange, IncrementalClassifier};
use crate::incremental_ht::{
    BridgeDeltaStats, HtChangeKind, IncrementalBridgeClassifier, IncrementalHtClassifier,
    IncrementalQoClassifier,
};
use crate::incremental_positive_abox::IncrementalPositiveAboxClassifier;
use crate::incremental_rules::IncrementalRulesClassifier;
use crate::json_io::{JAtom, JClause, JTerm};
use crate::orchestrate::{Classification, Config};

#[derive(Clone, Debug, Serialize)]
pub struct SourceIncrementalReceipt {
    pub revision: u64,
    pub route_before: String,
    pub route_after: String,
    pub route_migrated: bool,
    pub strategy: ChangeStrategy,
    pub reused_fixpoint: bool,
    pub reused_subsumptions: usize,
    pub reused_edges: usize,
    /// Adapter-specific retained work units: completion facts/edges, HT
    /// probes, QO query components, or retained rule-taxonomy facts.
    pub retained_states: usize,
    /// Adapter-specific states invalidated or rebuilt by this transaction.
    pub invalidated_states: usize,
    pub added_normalized_clauses: usize,
    pub removed_normalized_clauses: usize,
    pub added_rules: usize,
    pub removed_rules: usize,
    /// `false` identifies an honest batch safety fallback, never hidden reuse.
    pub meaningful_incremental_update: bool,
}

enum SourceBackend {
    Incremental {
        classifier: IncrementalClassifier,
        clauses: Vec<JClause>,
        ids: Vec<ClauseId>,
    },
    PositiveAbox(IncrementalPositiveAboxClassifier),
    Bridge {
        classifier: IncrementalBridgeClassifier,
        source_covered: bool,
        /// The retained public result is exactly the mapping of internal rows.
        publication_exact: bool,
    },
    TypedHt {
        classifier: IncrementalHtClassifier,
        clauses: Vec<JClause>,
        card: bool,
        nominal_ni: bool,
    },
    ProxyCard {
        classifier: IncrementalHtClassifier,
        clauses: Vec<JClause>,
    },
    QuasiOrder {
        classifier: IncrementalQoClassifier,
        clauses: Vec<JClause>,
    },
    Rules(IncrementalRulesClassifier),
    Mirror(IncrementalMirrorClassifier),
    ExactBatch,
}

struct IncrementalMirrorClassifier {
    slice_frontend: FrontendResult,
    bridge: IncrementalBridgeClassifier,
}

impl IncrementalMirrorClassifier {
    fn new(source: &str) -> Result<Option<(Self, Classification)>, String> {
        let Some(projection) = crate::orchestrate::mirror::prepare_incremental(source)
            .map_err(|error| error.to_string())?
        else {
            return Ok(None);
        };
        let Ok(slice_frontend) = normalize_selected(projection.slice_source(), "ht_bridge") else {
            return Ok(None);
        };
        let Ok(slice_classification) =
            classify_source_selected(projection.slice_source(), "ht_bridge")
        else {
            return Ok(None);
        };
        let Some(input) = with_route_environment("ht_bridge", || {
            crate::orchestrate::race::prepare_incremental_bridge(&slice_frontend)
        })?
        else {
            return Ok(None);
        };
        let Some(seed) = bridge_seed_result(&slice_frontend, &input, &slice_classification) else {
            return Ok(None);
        };
        let Ok(bridge) =
            IncrementalBridgeClassifier::from_exact_result(&slice_frontend.clauses, input, seed)
        else {
            return Ok(None);
        };
        let Some(classification) = projection.reconstruct(&slice_classification) else {
            return Ok(None);
        };
        Ok(Some((
            Self {
                slice_frontend,
                bridge,
            },
            classification,
        )))
    }

    fn updated(
        &self,
        source: &str,
    ) -> Result<Option<(Self, Classification, BridgeDeltaStats, usize, usize)>, String> {
        let Some(projection) = crate::orchestrate::mirror::prepare_incremental(source)
            .map_err(|error| error.to_string())?
        else {
            return Ok(None);
        };
        let Ok(slice_frontend) = normalize_selected(projection.slice_source(), "ht_bridge") else {
            return Ok(None);
        };
        let old_ids: Vec<ClauseId> = (0..self.slice_frontend.clauses.len() as ClauseId).collect();
        let (removed_ids, additions) = clause_delta(
            &self.slice_frontend.clauses,
            &old_ids,
            &slice_frontend.clauses,
        );
        let mut changed: Vec<JClause> = removed_ids
            .iter()
            .filter_map(|id| self.slice_frontend.clauses.get(*id as usize).cloned())
            .collect();
        changed.extend(additions.iter().cloned());
        let kind = match (removed_ids.is_empty(), additions.is_empty()) {
            (true, false) => HtChangeKind::Addition,
            (false, true) => HtChangeKind::Removal,
            _ => HtChangeKind::Replacement,
        };
        let Some(input) = with_route_environment("ht_bridge", || {
            crate::orchestrate::race::prepare_incremental_bridge(&slice_frontend)
        })?
        else {
            return Ok(None);
        };
        let Ok((bridge, stats)) = with_route_environment("ht_bridge", || {
            self.bridge
                .updated_typed(&slice_frontend.clauses, &changed, kind, input)
        })?
        else {
            return Ok(None);
        };
        let slice_classification = map_incremental_result(&slice_frontend, bridge.result());
        let Some(classification) = projection.reconstruct(&slice_classification) else {
            return Ok(None);
        };
        Ok(Some((
            Self {
                slice_frontend,
                bridge,
            },
            classification,
            stats,
            additions.len(),
            removed_ids.len(),
        )))
    }
}

pub struct SourceIncrementalClassifier {
    revision: u64,
    route: String,
    frontend: FrontendResult,
    /// Internal exact absolute-IRI classification (matches `frontend.iri_map`).
    classification: Classification,
    /// Public `--iris source` classification returned by `classification()`.
    public_classification: Classification,
    backend: SourceBackend,
}

impl SourceIncrementalClassifier {
    fn finish(
        revision: u64,
        route: String,
        frontend: FrontendResult,
        classification: Classification,
        backend: SourceBackend,
    ) -> Self {
        let public_classification = classification.clone();
        Self {
            revision,
            route,
            frontend,
            classification,
            public_classification,
            backend,
        }
    }

    fn refresh_public_classification(&mut self, source: &str) {
        let mut public = self.classification.clone();
        let use_source = crate::orchestrate::output_names::IriMode::from_env()
            .unwrap_or(crate::orchestrate::output_names::IriMode::Source)
            == crate::orchestrate::output_names::IriMode::Source;
        if use_source {
            if let Ok(abbrev) =
                crate::orchestrate::output_names::SourceAbbrev::from_functional_source(source)
            {
                abbrev.classification(&mut public);
            }
        }
        self.public_classification = public;
    }

    pub fn new(source: &str) -> Result<Self, String> {
        let mut this = Self::new_inner(source)?;
        this.refresh_public_classification(source);
        Ok(this)
    }

    fn new_inner(source: &str) -> Result<Self, String> {
        validate_incremental_source(source)?;
        let frontend = normalize_automatic(source)?;
        let route = frontend.route.clone();
        let source_covered = source_locality_requested() && positive_source_coverage(source, &frontend);
        if !retained_backend_allowed(&frontend) {
            let classification = classify_source_exact(source)?;
            return Ok(Self::finish(0, route, frontend, classification, SourceBackend::ExactBatch));
        }
        if let Some((classifier, classification)) = IncrementalMirrorClassifier::new(source)? {
            return Ok(Self::finish(
                0,
                "mirror_private".into(),
                frontend,
                classification,
                SourceBackend::Mirror(classifier),
            ));
        }
        if clause_state_is_complete(&frontend) {
            if let Ok(classifier) = with_route_environment(&route, || {
                IncrementalClassifier::new(frontend.clauses.clone())
            })? {
                let ids = classifier.clause_ids();
                let classification = map_incremental_result(&frontend, classifier.result());
                return Ok(Self::finish(
                    0,
                    route,
                    frontend,
                    classification,
                    SourceBackend::Incremental {
                        classifier,
                        clauses: Vec::new(), // filled below
                        ids,
                    },
                )
                .with_live_clauses());
            }
        }
        if route == "elc" && !frontend.abox_inconsistent {
            if let Some((classifier, result, consistent)) =
                IncrementalPositiveAboxClassifier::new(&frontend)
            {
                let mut classification = map_el_result(&frontend, result);
                classification.consistent = consistent;
                return Ok(Self::finish(
                    0,
                    route,
                    frontend,
                    classification,
                    SourceBackend::PositiveAbox(classifier),
                ));
            }
        }
        if let Some((input, certificate)) = with_route_environment(&route, || {
            crate::orchestrate::race::prepare_incremental_card_proxy(&frontend)
        })? {
            if let Ok(classifier) =
                IncrementalHtClassifier::new_card_typed(&frontend.clauses, input)
            {
                if let Some(result) = crate::orchestrate::race::certify_incremental_proxy_abox(
                    &certificate,
                    classifier.result(),
                ) {
                    let classification = map_incremental_result(&frontend, result);
                    return Ok(Self::finish(
                        0,
                        route,
                        frontend,
                        classification,
                        SourceBackend::ProxyCard {
                            classifier,
                            clauses: Vec::new(),
                        },
                    )
                    .with_live_clauses());
                }
            }
        }
        if let Some(input) = with_route_environment(&route, || {
            crate::orchestrate::race::prepare_incremental_card(&frontend)
        })? {
            if let Ok(classifier) =
                IncrementalHtClassifier::new_card_typed(&frontend.clauses, input)
            {
                let classification = map_incremental_result(&frontend, classifier.result());
                return Ok(Self::finish(
                    0,
                    route,
                    frontend,
                    classification,
                    SourceBackend::TypedHt {
                        classifier,
                        clauses: Vec::new(),
                        card: true,
                        nominal_ni: false,
                    },
                )
                .with_live_clauses());
            }
        }
        if let Some(input) = with_route_environment(&route, || {
            crate::orchestrate::race::prepare_incremental_nominal_ni(&frontend)
        })? {
            if let Ok(classifier) =
                IncrementalHtClassifier::new_nominal_ni_typed(&frontend.clauses, input)
            {
                let classification = map_incremental_result(&frontend, classifier.result());
                return Ok(Self::finish(
                    0,
                    route,
                    frontend,
                    classification,
                    SourceBackend::TypedHt {
                        classifier,
                        clauses: Vec::new(),
                        card: false,
                        nominal_ni: true,
                    },
                )
                .with_live_clauses());
            }
        }
        if route != "ht_bridge" {
            if let Some(input) = with_route_environment(&route, || {
                crate::orchestrate::race::prepare_incremental_bridge(&frontend)
            })? {
                // The bridge reads the route's switches when it classifies: with
                // the input of one configuration and the switches of another it
                // rebuilt the axioms from clauses and reported classes wrongly
                // unsatisfiable.
                let built = with_route_environment(&route, || {
                    IncrementalBridgeClassifier::new_typed(&frontend.clauses, input)
                })?;
                if let Ok(classifier) = built {
                    let classification = map_incremental_result(&frontend, classifier.result());
                    return Ok(Self::finish(
                        0,
                        route,
                        frontend,
                        classification,
                        SourceBackend::Bridge {
                            classifier,
                            source_covered,
                            publication_exact: true,
                        },
                    )
                    .with_live_clauses());
                }
            }
        }
        // The isolated automatic bridge is exact-supervisor-or-defer.  The
        // ordinary typed HT adapter is not a semantic substitute for it and
        // produced extra taxonomy rows on ORE 9944 when allowed to intercept
        // session initialization.  `ht_bridge` is seeded only after the exact
        // automatic classification below.
        let generic_ht_input = if generic_ht_adapter_allowed(&route) {
            with_route_environment(&route, || {
                crate::orchestrate::race::prepare_incremental_ht(&frontend)
            })?
        } else {
            None
        };
        if let Some(input) = generic_ht_input {
            if let Ok(classifier) = IncrementalHtClassifier::new_typed(&frontend.clauses, input) {
                let classification = map_incremental_result(&frontend, classifier.result());
                return Ok(Self::finish(
                    0,
                    route,
                    frontend,
                    classification,
                    SourceBackend::TypedHt {
                        classifier,
                        clauses: Vec::new(),
                        card: false,
                        nominal_ni: false,
                    },
                )
                .with_live_clauses());
            }
        }
        let quasi_order_classifier = if generic_ht_adapter_allowed(&route) {
            with_route_environment(&route, || {
                crate::orchestrate::race::prepare_incremental_qo(&frontend).and_then(|input| {
                    IncrementalQoClassifier::new_typed(&frontend.clauses, input).ok()
                })
            })?
        } else {
            None
        };
        if let Some(classifier) = quasi_order_classifier {
            let classification = map_incremental_result(&frontend, classifier.result());
            return Ok(Self::finish(
                0,
                route,
                frontend,
                classification,
                SourceBackend::QuasiOrder {
                    classifier,
                    clauses: Vec::new(),
                },
            )
            .with_live_clauses());
        }
        let classification = classify_source_exact(source)?;
        let seeded_bridge = if route == "ht_bridge" {
            with_route_environment(&route, || {
                crate::orchestrate::race::prepare_incremental_bridge(&frontend).and_then(|input| {
                    bridge_seed_result(&frontend, &input, &classification).and_then(|result| {
                        IncrementalBridgeClassifier::from_exact_result(
                            &frontend.clauses,
                            input,
                            result,
                        )
                        .ok()
                    })
                })
            })?
        } else {
            None
        };
        let backend = if let Some(classifier) = seeded_bridge {
            SourceBackend::Bridge {
                publication_exact: map_incremental_result(&frontend, classifier.result()) == classification,
                classifier,
                source_covered,
            }
        } else if route == "ht_rules" {
            SourceBackend::Rules(IncrementalRulesClassifier::new(
                &frontend,
                classification.clone(),
            ))
        } else {
            SourceBackend::ExactBatch
        };
        Ok(Self::finish(0, route, frontend, classification, backend))
    }

    fn with_live_clauses(mut self) -> Self {
        if let SourceBackend::Incremental { clauses, .. } = &mut self.backend {
            *clauses = self.frontend.clauses.clone();
        }
        if let SourceBackend::TypedHt { clauses, .. } = &mut self.backend {
            *clauses = self.frontend.clauses.clone();
        }
        if let SourceBackend::ProxyCard { clauses, .. } = &mut self.backend {
            *clauses = self.frontend.clauses.clone();
        }
        if let SourceBackend::QuasiOrder { clauses, .. } = &mut self.backend {
            *clauses = self.frontend.clauses.clone();
        }
        self
    }

    /// Atomically replace the complete flattened source ontology.
    pub fn replace_source(&mut self, source: &str) -> Result<SourceIncrementalReceipt, String> {
        let receipt = self.replace_source_inner(source)?;
        self.refresh_public_classification(source);
        Ok(receipt)
    }

    fn replace_source_inner(&mut self, source: &str) -> Result<SourceIncrementalReceipt, String> {
        let timing = std::env::var_os("KM_TIMING").is_some();
        let mut phase_started = std::time::Instant::now();
        let mut lap = |phase: &str| {
            if timing {
                eprintln!("source incremental phase={phase} elapsed_s={}", phase_started.elapsed().as_secs_f64());
                phase_started = std::time::Instant::now();
            }
        };
        validate_incremental_source(source)?;
        lap("validate");
        let mut candidate = normalize_automatic(source)?;
        lap("normalize");
        let route_before = self.route.clone();
        let mut route_after = candidate.route.clone();

        // The Wine-shaped NI batch route has an exact source-profile fence, so
        // a source edit first appears as a route migration. Tentatively rebuild
        // its route-specific typed input when the complete
        // no-nominal-introduction gate still holds; the delta block below only
        // commits this candidate when the edit is also semantically redundant.
        // Fresh sessions continue to use the ordinary automatic route.
        let continuing_nominal_ni = matches!(
            &self.backend,
            SourceBackend::TypedHt {
                nominal_ni: true,
                ..
            }
        ) && route_before == "nominal_ni_tbox"
            && route_after != route_before;
        if continuing_nominal_ni {
            let specialist_candidate = normalize_selected(source, &route_before)?;
            if with_route_environment(&route_before, || {
                crate::orchestrate::race::prepare_incremental_nominal_ni(&specialist_candidate)
                    .is_some()
            })? {
                candidate = specialist_candidate;
                route_after.clone_from(&route_before);
            }
        }
        if !retained_backend_allowed(&candidate) {
            return self.exact_rebuild(source, candidate, route_before, route_after);
        }

        if let SourceBackend::Mirror(classifier) = &self.backend {
            if let Some((next, classification, stats, _, _)) = classifier.updated(source)? {
                let (removed, added) =
                    clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                let (removed_rules, added_rules) =
                    sequence_change_counts(&self.frontend.rules, &candidate.rules);
                let meaningful = stats.reused_queries > 0;
                self.revision += 1;
                self.route = "mirror_private".into();
                self.frontend = candidate;
                self.classification = classification;
                self.backend = SourceBackend::Mirror(next);
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != "mirror_private",
                    route_before,
                    route_after: "mirror_private".into(),
                    strategy: if meaningful {
                        ChangeStrategy::HtDelta
                    } else {
                        ChangeStrategy::ExactRebuild
                    },
                    reused_fixpoint: meaningful,
                    reused_subsumptions: stats.reused_subsumptions,
                    reused_edges: 0,
                    retained_states: stats.reused_queries,
                    invalidated_states: stats.rebuilt_queries,
                    added_normalized_clauses: added,
                    removed_normalized_clauses: removed,
                    added_rules,
                    removed_rules,
                    meaningful_incremental_update: meaningful,
                });
            }
        }

        if let SourceBackend::PositiveAbox(classifier) = &mut self.backend {
            if let Some(update) = classifier.update(&candidate)? {
                let (removed, added) =
                    clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                let (removed_rules, added_rules) =
                    sequence_change_counts(&self.frontend.rules, &candidate.rules);
                let meaningful = update.stats.reused_fixpoint;
                let mut classification = map_el_result(&candidate, update.result);
                classification.consistent = update.consistent;
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification;
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: if meaningful {
                        ChangeStrategy::ElDelta
                    } else {
                        ChangeStrategy::ExactRebuild
                    },
                    reused_fixpoint: update.stats.reused_fixpoint,
                    reused_subsumptions: update.stats.reused_subsumptions,
                    reused_edges: update.stats.reused_edges,
                    retained_states: update
                        .stats
                        .reused_subsumptions
                        .saturating_add(update.stats.reused_edges),
                    invalidated_states: update
                        .stats
                        .new_subsumptions
                        .saturating_add(update.stats.new_edges),
                    added_normalized_clauses: added,
                    removed_normalized_clauses: removed,
                    added_rules,
                    removed_rules,
                    meaningful_incremental_update: meaningful,
                });
            }
        }

        if let SourceBackend::Bridge {
            classifier,
            source_covered,
            publication_exact,
        } = &mut self.backend
        {
            lap("bridge-entry");
            // The frontend owns the exact normalized clauses for this revision.
            // Borrow until publication; failed updates leave this snapshot intact.
            let clauses = &self.frontend.clauses;
            let old_ids: Vec<ClauseId> = (0..clauses.len() as ClauseId).collect();
            let (removed_ids, additions) = clause_delta(clauses, &old_ids, &candidate.clauses);
            lap("clause-delta");
            let mut changed: Vec<JClause> = removed_ids
                .iter()
                .filter_map(|id| clauses.get(*id as usize).cloned())
                .collect();
            changed.extend(additions.iter().cloned());
            let kind = match (removed_ids.is_empty(), additions.is_empty()) {
                (true, false) => HtChangeKind::Addition,
                (false, true) => HtChangeKind::Removal,
                _ => HtChangeKind::Replacement,
            };
            if let Some(input) = with_route_environment(&route_after, || {
                crate::orchestrate::race::prepare_incremental_bridge(&candidate)
            })? {
                lap("bridge-prepare");
                let candidate_covered = source_locality_requested()
                    && positive_source_coverage(source, &candidate);
                let source_activation = candidate_covered && *source_covered
                    && self.frontend.iri_map == candidate.iri_map
                    && self.frontend.rbox == candidate.rbox
                    && classifier.source_axioms_match(&self.frontend.source_axioms)
                    && input.source_axioms == candidate.source_axioms;
                lap("source-coverage");
                let update = with_route_environment(&route_after, || {
                    let activation = std::env::var_os("KM_INCREMENTAL_CONJUNCTIVE").is_some()
                        && self.frontend.iri_map == candidate.iri_map
                        && positive_bridge_activation_profile(&self.frontend)
                        && positive_bridge_activation_profile(&candidate);
                    classifier.updated_typed_with_source_module(
                        &candidate.clauses, &changed, kind, input, activation, source_activation,
                        |input, subjects| {
                            if std::env::var_os("KM_INCREMENTAL_SOURCE_MODULE").is_none() { return None; }
                            classify_positive_source_module(source, &candidate, input, subjects)
                        })
                })?;
                lap("bridge-update");
                if let Err(error) = &update {
                    if std::env::var_os("KM_TIMING").is_some() {
                        eprintln!("bridge incremental delta declined: {error}");
                    }
                }
                if let Ok((next, stats)) = update {
                    let meaningful = stats.reused_queries > 0;
                    if !*publication_exact || !update_mapped_incremental_result(
                        &self.frontend, &candidate, classifier.result_ref(), next.result_ref(),
                        &mut self.classification,
                    ) {
                        self.classification = map_incremental_result(&candidate, next.result());
                    }
                    *publication_exact = true;
                    *classifier = next;
                    *source_covered = candidate_covered;
                    self.revision += 1;
                    self.route = route_after.clone();
                    self.frontend = candidate;
                    lap("publish");
                    return Ok(SourceIncrementalReceipt {
                        revision: self.revision,
                        route_migrated: route_before != route_after,
                        route_before,
                        route_after,
                        strategy: if meaningful {
                            ChangeStrategy::HtDelta
                        } else {
                            ChangeStrategy::ExactRebuild
                        },
                        reused_fixpoint: meaningful,
                        reused_subsumptions: stats.reused_subsumptions,
                        reused_edges: 0,
                        retained_states: stats.reused_queries,
                        invalidated_states: stats.rebuilt_queries,
                        added_normalized_clauses: additions.len(),
                        removed_normalized_clauses: removed_ids.len(),
                        added_rules: 0,
                        removed_rules: 0,
                        meaningful_incremental_update: meaningful,
                    });
                }
            }
        }

        if let SourceBackend::ProxyCard {
            classifier,
            clauses,
            ..
        } = &self.backend
        {
            let old_ids: Vec<ClauseId> = (0..clauses.len() as ClauseId).collect();
            let (removed_ids, additions) = clause_delta(clauses, &old_ids, &candidate.clauses);
            let mut changed: Vec<JClause> = removed_ids
                .iter()
                .filter_map(|id| clauses.get(*id as usize).cloned())
                .collect();
            changed.extend(additions.iter().cloned());
            let kind = match (removed_ids.is_empty(), additions.is_empty()) {
                (true, false) => HtChangeKind::Addition,
                (false, true) => HtChangeKind::Removal,
                _ => HtChangeKind::Replacement,
            };
            let update = with_route_environment(&route_after, || {
                crate::orchestrate::race::prepare_incremental_card_proxy(&candidate).and_then(
                    |(input, certificate)| {
                        classifier
                            .updated_card_typed(&candidate.clauses, &changed, kind, input)
                            .ok()
                            .and_then(|(next, stats)| {
                                crate::orchestrate::race::certify_incremental_proxy_abox(
                                    &certificate,
                                    next.result(),
                                )
                                .map(|result| (next, stats, result))
                            })
                    },
                )
            })?;
            if let Some((next, stats, result)) = update {
                let classification = map_incremental_result(&candidate, result);
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification;
                self.backend = SourceBackend::ProxyCard {
                    classifier: next,
                    clauses: self.frontend.clauses.clone(),
                };
                let meaningful = stats.reused_probes > 0 || stats.resumed_models > 0;
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: if meaningful {
                        ChangeStrategy::HtDelta
                    } else {
                        ChangeStrategy::ExactRebuild
                    },
                    reused_fixpoint: meaningful,
                    reused_subsumptions: stats.reused_subsumptions,
                    reused_edges: stats.reused_edges,
                    retained_states: stats.reused_probes.saturating_add(stats.resumed_models),
                    invalidated_states: stats.rebuilt_probes,
                    added_normalized_clauses: additions.len(),
                    removed_normalized_clauses: removed_ids.len(),
                    added_rules: 0,
                    removed_rules: 0,
                    meaningful_incremental_update: meaningful,
                });
            }
        }

        let typed_ht_card = matches!(&self.backend, SourceBackend::TypedHt { card: true, .. });
        let typed_ht_nominal_ni = matches!(
            &self.backend,
            SourceBackend::TypedHt {
                nominal_ni: true,
                ..
            }
        );
        let typed_ht_input = with_route_environment(&route_after, || {
            if typed_ht_card {
                crate::orchestrate::race::prepare_incremental_card(&candidate)
            } else if typed_ht_nominal_ni {
                crate::orchestrate::race::prepare_incremental_nominal_ni(&candidate)
            } else {
                crate::orchestrate::race::prepare_incremental_ht(&candidate)
            }
        })?;
        if let (
            SourceBackend::TypedHt {
                classifier,
                clauses,
                card,
                nominal_ni,
            },
            Some(input),
        ) = (&self.backend, typed_ht_input)
        {
            let old_ids: Vec<ClauseId> = (0..clauses.len() as ClauseId).collect();
            let (removed_ids, additions) = clause_delta(clauses, &old_ids, &candidate.clauses);
            let removed_clauses: Vec<JClause> = removed_ids
                .iter()
                .filter_map(|id| clauses.get(*id as usize).cloned())
                .collect();
            let mut changed = removed_clauses.clone();
            changed.extend(additions.iter().cloned());
            let kind = match (removed_ids.is_empty(), additions.is_empty()) {
                (true, false) => HtChangeKind::Addition,
                (false, true) => HtChangeKind::Removal,
                _ => HtChangeKind::Replacement,
            };
            // The 10702 TBox specialist omits its fixed, validated ABox from
            // each model probe. Retaining it across a profile migration is
            // therefore sound only for named-class axioms proved redundant:
            // additions must already follow from the old taxonomy, and every
            // removal must still follow from the candidate taxonomy. Other
            // edits take the full exact automatic fallback below.
            let guarded_nominal_ni_tbox = *nominal_ni && route_before == "nominal_ni_tbox";
            let nominal_ni_delta_safe = !guarded_nominal_ni_tbox
                || (additions.iter().all(|clause| {
                    published_subclass_entailment(&self.frontend, &self.classification, clause)
                }) && removed_clauses
                    .iter()
                    .all(|clause| published_subclass_pair(clause).is_some()));
            let update = nominal_ni_delta_safe.then(|| {
                if *card {
                    classifier.updated_card_typed(&candidate.clauses, &changed, kind, input)
                } else if *nominal_ni {
                    classifier.updated_nominal_ni_typed(&candidate.clauses, &changed, kind, input)
                } else {
                    classifier.updated_typed(&candidate.clauses, &changed, kind, input)
                }
            });
            if let Some(Ok((next, stats))) = update {
                let classification = map_incremental_result(&candidate, next.result());
                let nominal_ni_result_safe = !guarded_nominal_ni_tbox
                    || removed_clauses.iter().all(|clause| {
                        published_subclass_entailment(&candidate, &classification, clause)
                    });
                if nominal_ni_result_safe {
                    self.revision += 1;
                    self.route = route_after.clone();
                    self.frontend = candidate;
                    self.classification = classification;
                    self.backend = SourceBackend::TypedHt {
                        classifier: next,
                        clauses: self.frontend.clauses.clone(),
                        card: *card,
                        nominal_ni: *nominal_ni,
                    };
                    let meaningful = stats.reused_probes > 0 || stats.resumed_models > 0;
                    return Ok(SourceIncrementalReceipt {
                        revision: self.revision,
                        route_migrated: route_before != route_after,
                        route_before,
                        route_after,
                        strategy: if meaningful {
                            ChangeStrategy::HtDelta
                        } else {
                            ChangeStrategy::ExactRebuild
                        },
                        reused_fixpoint: meaningful,
                        reused_subsumptions: stats.reused_subsumptions,
                        reused_edges: stats.reused_edges,
                        retained_states: stats.reused_probes.saturating_add(stats.resumed_models),
                        invalidated_states: stats.rebuilt_probes,
                        added_normalized_clauses: additions.len(),
                        removed_normalized_clauses: removed_ids.len(),
                        added_rules: 0,
                        removed_rules: 0,
                        meaningful_incremental_update: meaningful,
                    });
                }
            }
        }

        if let SourceBackend::QuasiOrder {
            classifier,
            clauses,
        } = &self.backend
        {
            let old_ids: Vec<ClauseId> = (0..clauses.len() as ClauseId).collect();
            let (removed_ids, additions) = clause_delta(clauses, &old_ids, &candidate.clauses);
            let removed_clauses: Vec<JClause> = removed_ids
                .iter()
                .filter_map(|id| clauses.get(*id as usize).cloned())
                .collect();
            let mut changed = removed_clauses;
            changed.extend(additions.iter().cloned());
            let kind = match (removed_ids.is_empty(), additions.is_empty()) {
                (true, false) => HtChangeKind::Addition,
                (false, true) => HtChangeKind::Removal,
                _ => HtChangeKind::Replacement,
            };
            let update = with_route_environment(&route_after, || {
                crate::orchestrate::race::prepare_incremental_qo(&candidate).and_then(|input| {
                    classifier
                        .updated_typed(&candidate.clauses, &changed, kind, input)
                        .ok()
                })
            })?;
            if let Some((next, stats)) = update {
                let classification = map_incremental_result(&candidate, next.result());
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification;
                self.backend = SourceBackend::QuasiOrder {
                    classifier: next,
                    clauses: self.frontend.clauses.clone(),
                };
                let meaningful = stats.reused_queries > 0;
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: if meaningful {
                        ChangeStrategy::HtDelta
                    } else {
                        ChangeStrategy::ExactRebuild
                    },
                    reused_fixpoint: meaningful,
                    reused_subsumptions: stats.reused_subsumptions,
                    reused_edges: 0,
                    retained_states: stats.reused_queries,
                    invalidated_states: stats.rebuilt_queries,
                    added_normalized_clauses: additions.len(),
                    removed_normalized_clauses: removed_ids.len(),
                    added_rules: 0,
                    removed_rules: 0,
                    meaningful_incremental_update: meaningful,
                });
            }
        }

        if let SourceBackend::Rules(classifier) = &self.backend {
            if let Some(update) = classifier.updated(&candidate)? {
                let (removed, added) =
                    clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                let (removed_rules, added_rules) =
                    sequence_change_counts(&self.frontend.rules, &candidate.rules);
                let reused_subsumptions = update.reused_subsumptions;
                let reused_fixpoint = update.probe_reused;
                let retained_taxonomy = update.retained_taxonomy;
                let classification = update.classification;
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification.clone();
                self.backend = SourceBackend::Rules(IncrementalRulesClassifier::with_taxonomy(
                    &self.frontend,
                    classification,
                    retained_taxonomy,
                ));
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: ChangeStrategy::HtDelta,
                    reused_fixpoint,
                    reused_subsumptions,
                    reused_edges: 0,
                    retained_states: reused_subsumptions + usize::from(reused_fixpoint),
                    invalidated_states: added
                        .saturating_add(removed)
                        .saturating_add(added_rules)
                        .saturating_add(removed_rules),
                    added_normalized_clauses: added,
                    removed_normalized_clauses: removed,
                    added_rules,
                    removed_rules,
                    meaningful_incremental_update: true,
                });
            }
        }

        if clause_state_is_complete(&candidate) {
            if names_individuals(&self.frontend) || names_individuals(&candidate) {
                // Classified afresh below.
            } else if let SourceBackend::Incremental {
                classifier,
                clauses,
                ids,
            } = &mut self.backend
            {
                let (remove_ids, additions) = clause_delta(clauses, ids, &candidate.clauses);
                let additions_in_classifier_order = additions.clone();
                match with_route_environment(&route_after, || {
                    classifier.apply_change(&remove_ids, additions)
                })? {
                    Ok(change) => {
                        let classification =
                            map_incremental_result(&candidate, classifier.result());
                        // IncrementalClassifier preserves retained clause order
                        // and appends every new stable id. Frontend order can
                        // insert newly normalized clauses in the middle. Keep
                        // this parallel vector in classifier/id order or a
                        // later removal will associate an id with the wrong
                        // clause and retract unrelated axioms.
                        let removed: BTreeSet<ClauseId> = remove_ids.iter().copied().collect();
                        let mut ordered: Vec<JClause> = clauses
                            .iter()
                            .zip(ids.iter())
                            .filter_map(|(clause, id)| {
                                (!removed.contains(id)).then(|| clause.clone())
                            })
                            .collect();
                        ordered.extend(additions_in_classifier_order);
                        *clauses = ordered;
                        *ids = classifier.clause_ids();
                        debug_assert_eq!(clauses.len(), ids.len());
                        self.revision += 1;
                        self.route = route_after.clone();
                        self.frontend = candidate;
                        self.classification = classification;
                        return Ok(receipt_from_change(
                            self.revision,
                            route_before,
                            route_after,
                            change,
                        ));
                    }
                    Err(_) => {
                        // The retained adapter declined.  Exact classification
                        // below is the transactional fallback; no partial state
                        // from a failed IncrementalClassifier operation commits.
                    }
                }
            }

            if let Ok(classifier) = with_route_environment(&route_after, || {
                IncrementalClassifier::new(candidate.clauses.clone())
            })? {
                let classification = map_incremental_result(&candidate, classifier.result());
                let ids = classifier.clause_ids();
                let (removed, added) =
                    clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                let (removed_rules, added_rules) =
                    sequence_change_counts(&self.frontend.rules, &candidate.rules);
                let rebuilt_states = candidate
                    .clauses
                    .len()
                    .saturating_add(candidate.rules.len());
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification;
                self.backend = SourceBackend::Incremental {
                    clauses: self.frontend.clauses.clone(),
                    classifier,
                    ids,
                };
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: ChangeStrategy::ExactRebuild,
                    reused_fixpoint: false,
                    reused_subsumptions: 0,
                    reused_edges: 0,
                    retained_states: 0,
                    invalidated_states: rebuilt_states,
                    added_normalized_clauses: added,
                    removed_normalized_clauses: removed,
                    added_rules,
                    removed_rules,
                    meaningful_incremental_update: false,
                });
            }
        }

        if let Some((input, certificate)) = with_route_environment(&route_after, || {
            crate::orchestrate::race::prepare_incremental_card_proxy(&candidate)
        })? {
            if let Ok(classifier) =
                IncrementalHtClassifier::new_card_typed(&candidate.clauses, input)
            {
                if let Some(result) = crate::orchestrate::race::certify_incremental_proxy_abox(
                    &certificate,
                    classifier.result(),
                ) {
                    let classification = map_incremental_result(&candidate, result);
                    let (removed, added) =
                        clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                    let (removed_rules, added_rules) =
                        sequence_change_counts(&self.frontend.rules, &candidate.rules);
                    let rebuilt_states = candidate
                        .clauses
                        .len()
                        .saturating_add(candidate.rules.len());
                    self.revision += 1;
                    self.route = route_after.clone();
                    self.frontend = candidate;
                    self.classification = classification;
                    self.backend = SourceBackend::ProxyCard {
                        classifier,
                        clauses: self.frontend.clauses.clone(),
                    };
                    return Ok(SourceIncrementalReceipt {
                        revision: self.revision,
                        route_migrated: route_before != route_after,
                        route_before,
                        route_after,
                        strategy: ChangeStrategy::ExactRebuild,
                        reused_fixpoint: false,
                        reused_subsumptions: 0,
                        reused_edges: 0,
                        retained_states: 0,
                        invalidated_states: rebuilt_states,
                        added_normalized_clauses: added,
                        removed_normalized_clauses: removed,
                        added_rules,
                        removed_rules,
                        meaningful_incremental_update: false,
                    });
                }
            }
        }

        if let Some(input) = with_route_environment(&route_after, || {
            crate::orchestrate::race::prepare_incremental_card(&candidate)
        })? {
            if let Ok(classifier) =
                IncrementalHtClassifier::new_card_typed(&candidate.clauses, input)
            {
                let classification = map_incremental_result(&candidate, classifier.result());
                let (removed, added) =
                    clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                let (removed_rules, added_rules) =
                    sequence_change_counts(&self.frontend.rules, &candidate.rules);
                let rebuilt_states = candidate
                    .clauses
                    .len()
                    .saturating_add(candidate.rules.len());
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification;
                self.backend = SourceBackend::TypedHt {
                    classifier,
                    clauses: self.frontend.clauses.clone(),
                    card: true,
                    nominal_ni: false,
                };
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: ChangeStrategy::ExactRebuild,
                    reused_fixpoint: false,
                    reused_subsumptions: 0,
                    reused_edges: 0,
                    retained_states: 0,
                    invalidated_states: rebuilt_states,
                    added_normalized_clauses: added,
                    removed_normalized_clauses: removed,
                    added_rules,
                    removed_rules,
                    meaningful_incremental_update: false,
                });
            }
        }

        if let Some(input) = with_route_environment(&route_after, || {
            crate::orchestrate::race::prepare_incremental_nominal_ni(&candidate)
        })? {
            if let Ok(classifier) =
                IncrementalHtClassifier::new_nominal_ni_typed(&candidate.clauses, input)
            {
                let classification = map_incremental_result(&candidate, classifier.result());
                let (removed, added) =
                    clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                let (removed_rules, added_rules) =
                    sequence_change_counts(&self.frontend.rules, &candidate.rules);
                let rebuilt_states = candidate
                    .clauses
                    .len()
                    .saturating_add(candidate.rules.len());
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification;
                self.backend = SourceBackend::TypedHt {
                    classifier,
                    clauses: self.frontend.clauses.clone(),
                    card: false,
                    nominal_ni: true,
                };
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: ChangeStrategy::ExactRebuild,
                    reused_fixpoint: false,
                    reused_subsumptions: 0,
                    reused_edges: 0,
                    retained_states: 0,
                    invalidated_states: rebuilt_states,
                    added_normalized_clauses: added,
                    removed_normalized_clauses: removed,
                    added_rules,
                    removed_rules,
                    meaningful_incremental_update: false,
                });
            }
        }

        if route_after != "ht_bridge" {
            if let Some(input) = with_route_environment(&route_after, || {
                crate::orchestrate::race::prepare_incremental_bridge(&candidate)
            })? {
                // The bridge reads the route's switches when it classifies: with
                // the input of one configuration and the switches of another it
                // rebuilt the axioms from clauses and reported classes wrongly
                // unsatisfiable.
                let built = with_route_environment(&route_after, || {
                    IncrementalBridgeClassifier::new_typed(&candidate.clauses, input)
                })?;
                if let Ok(classifier) = built {
                    let classification = map_incremental_result(&candidate, classifier.result());
                    let (removed, added) =
                        clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                    let (removed_rules, added_rules) =
                        sequence_change_counts(&self.frontend.rules, &candidate.rules);
                    let rebuilt_states = candidate
                        .clauses
                        .len()
                        .saturating_add(candidate.rules.len());
                    self.revision += 1;
                    self.route = route_after.clone();
                    self.frontend = candidate;
                    self.classification = classification;
                    self.backend = SourceBackend::Bridge {
                        publication_exact: true,
                        classifier,
                        source_covered: source_locality_requested()
                            && positive_source_coverage(source, &self.frontend),
                    };
                    return Ok(SourceIncrementalReceipt {
                        revision: self.revision,
                        route_migrated: route_before != route_after,
                        route_before,
                        route_after,
                        strategy: ChangeStrategy::ExactRebuild,
                        reused_fixpoint: false,
                        reused_subsumptions: 0,
                        reused_edges: 0,
                        retained_states: 0,
                        invalidated_states: rebuilt_states,
                        added_normalized_clauses: added,
                        removed_normalized_clauses: removed,
                        added_rules,
                        removed_rules,
                        meaningful_incremental_update: false,
                    });
                }
            }
        }

        // Keep the same exact boundary after a retained bridge decline.  A
        // bridge update may fall through to the automatic classifier, but it
        // must never migrate silently to ordinary typed HT under the same
        // public route name.
        let generic_ht_input = if generic_ht_adapter_allowed(&route_after) {
            with_route_environment(&route_after, || {
                crate::orchestrate::race::prepare_incremental_ht(&candidate)
            })?
        } else {
            None
        };
        if let Some(input) = generic_ht_input {
            if let Ok(classifier) = IncrementalHtClassifier::new_typed(&candidate.clauses, input) {
                let classification = map_incremental_result(&candidate, classifier.result());
                let (removed, added) =
                    clause_change_counts(&self.frontend.clauses, &candidate.clauses);
                let (removed_rules, added_rules) =
                    sequence_change_counts(&self.frontend.rules, &candidate.rules);
                let rebuilt_states = candidate
                    .clauses
                    .len()
                    .saturating_add(candidate.rules.len());
                self.revision += 1;
                self.route = route_after.clone();
                self.frontend = candidate;
                self.classification = classification;
                self.backend = SourceBackend::TypedHt {
                    classifier,
                    clauses: self.frontend.clauses.clone(),
                    card: false,
                    nominal_ni: false,
                };
                return Ok(SourceIncrementalReceipt {
                    revision: self.revision,
                    route_migrated: route_before != route_after,
                    route_before,
                    route_after,
                    strategy: ChangeStrategy::ExactRebuild,
                    reused_fixpoint: false,
                    reused_subsumptions: 0,
                    reused_edges: 0,
                    retained_states: 0,
                    invalidated_states: rebuilt_states,
                    added_normalized_clauses: added,
                    removed_normalized_clauses: removed,
                    added_rules,
                    removed_rules,
                    meaningful_incremental_update: false,
                });
            }
        }

        self.exact_rebuild(source, candidate, route_before, route_after)
    }

    /// Classify the new revision through the exact automatic pipeline and
    /// retain only a backend that is exact for it.
    fn exact_rebuild(
        &mut self,
        source: &str,
        candidate: FrontendResult,
        route_before: String,
        route_after: String,
    ) -> Result<SourceIncrementalReceipt, String> {
        let classification = classify_source_exact(source)?;
        let removed = self.frontend.clauses.len();
        let added = candidate.clauses.len();
        let removed_rules = self.frontend.rules.len();
        let added_rules = candidate.rules.len();
        let seeded_bridge = if route_after == "ht_bridge" {
            with_route_environment(&route_after, || {
                crate::orchestrate::race::prepare_incremental_bridge(&candidate).and_then(|input| {
                    bridge_seed_result(&candidate, &input, &classification).and_then(|result| {
                        IncrementalBridgeClassifier::from_exact_result(
                            &candidate.clauses,
                            input,
                            result,
                        )
                        .ok()
                    })
                })
            })?
        } else {
            None
        };
        self.revision += 1;
        self.route = route_after.clone();
        self.frontend = candidate;
        self.classification = classification;
        self.backend = if !retained_backend_allowed(&self.frontend) {
            SourceBackend::ExactBatch
        } else if let Some(classifier) = seeded_bridge {
            SourceBackend::Bridge {
                publication_exact: map_incremental_result(&self.frontend, classifier.result()) == self.classification,
                classifier,
                source_covered: source_locality_requested()
                    && positive_source_coverage(source, &self.frontend),
            }
        } else if route_after == "elc" && !self.frontend.abox_inconsistent {
            IncrementalPositiveAboxClassifier::new(&self.frontend)
                .map(|(classifier, _, _)| SourceBackend::PositiveAbox(classifier))
                .unwrap_or(SourceBackend::ExactBatch)
        } else if route_after == "ht_rules" {
            SourceBackend::Rules(IncrementalRulesClassifier::new(
                &self.frontend,
                self.classification.clone(),
            ))
        } else {
            SourceBackend::ExactBatch
        };
        Ok(SourceIncrementalReceipt {
            revision: self.revision,
            route_migrated: route_before != route_after,
            route_before,
            route_after,
            strategy: ChangeStrategy::ExactRebuild,
            reused_fixpoint: false,
            reused_subsumptions: 0,
            reused_edges: 0,
            retained_states: 0,
            invalidated_states: self
                .frontend
                .clauses
                .len()
                .saturating_add(self.frontend.rules.len()),
            added_normalized_clauses: added,
            removed_normalized_clauses: removed,
            added_rules,
            removed_rules,
            meaningful_incremental_update: false,
        })
    }

    pub fn classification(&self) -> &Classification {
        &self.public_classification
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn route(&self) -> &str {
        &self.route
    }

    pub fn retained_backend(&self) -> bool {
        matches!(
            self.backend,
            SourceBackend::Incremental { .. }
                | SourceBackend::PositiveAbox(_)
                | SourceBackend::Bridge { .. }
                | SourceBackend::TypedHt { .. }
                | SourceBackend::ProxyCard { .. }
                | SourceBackend::QuasiOrder { .. }
                | SourceBackend::Mirror(_)
                | SourceBackend::Rules(_)
        )
    }
}

fn receipt_from_change(
    revision: u64,
    route_before: String,
    route_after: String,
    change: IncrementalChange,
) -> SourceIncrementalReceipt {
    let meaningful = matches!(
        change.strategy,
        ChangeStrategy::ElDelta | ChangeStrategy::CbDelta | ChangeStrategy::HtDelta
    );
    SourceIncrementalReceipt {
        revision,
        route_migrated: route_before != route_after,
        route_before,
        route_after,
        strategy: change.strategy,
        reused_fixpoint: change.reused_fixpoint,
        reused_subsumptions: change.reused_subsumptions,
        reused_edges: change.reused_edges,
        retained_states: change
            .reused_subsumptions
            .saturating_add(change.reused_edges),
        invalidated_states: change.new_subsumptions.saturating_add(change.new_edges),
        added_normalized_clauses: change.added_clauses,
        removed_normalized_clauses: change.removed_clauses,
        added_rules: 0,
        removed_rules: 0,
        meaningful_incremental_update: meaningful,
    }
}

/// The lower-level retained state is complete only for routes whose semantics
/// are entirely represented by the normalized clauses.  Typed HT adapters will
/// relax these exclusions one route at a time while preserving this gate.
/// Whether a retained backend may answer from this normalized revision. The
/// session normalizes without the `DataHasValue` conversion of data-property
/// assertions that the batch pipeline applies on demand
/// (`orchestrate::frontend_run::run_ofn_split_cached`), so a revision whose
/// frontend reports uncarried assertions has a clause view and typed payload
/// that lack them: every retained backend would classify a weaker ontology
/// (`⊤ ⊑ ≤2 u` with three `u` values on one individual was answered
/// consistent). Such a revision is classified by the exact automatic pipeline
/// alone.
fn retained_backend_allowed(frontend: &FrontendResult) -> bool {
    frontend.uncarried_data_assertions == 0
}

/// The revision has assertions or a typed individual. Its clauses then get no
/// retained state (`incremental::retained_cb_state_applies`), even if none of
/// them names the individual.
fn names_individuals(frontend: &FrontendResult) -> bool {
    frontend.profile.source.abox_axioms != 0 || !frontend.nominal_abox.is_empty()
}

fn clause_state_is_complete(frontend: &FrontendResult) -> bool {
    let route = frontend.route.as_str();
    let clause_route = route == "elc"
        || route == "elc_cert"
        || route == "certified_el_production"
        || route == "production_all"
        || route == "production_all8"
        || route == "production_all1"
        || route.starts_with("cb_")
        || route == "seq_on"
        || route == "seq_off";
    let exact_nominal_clause_route = matches!(route, "nominals" | "certified_nominals")
        && frontend.nominal_abox.complete
        && frontend.nominal_abox.unsupported.is_empty();
    (clause_route || exact_nominal_clause_route)
        && frontend.rbox.is_empty()
        && frontend.cardinalities.is_empty()
        && frontend.rules.is_empty()
        && ((clause_route
            && frontend.nominal_abox.is_empty()
            && frontend.profile.source.abox_axioms == 0)
            || exact_nominal_clause_route)
}

fn generic_ht_adapter_allowed(route: &str) -> bool {
    route != "ht_bridge"
}

fn positive_bridge_activation_profile(frontend: &FrontendResult) -> bool {
    let s = &frontend.profile.source;
    s.abox_axioms == 0 && s.rule_axioms == 0 && s.distinct_individuals == 0
        && s.declared_named_individuals == 0 && s.distinct_data_properties == 0
        && s.declared_data_properties == 0 && s.datatype_constructors == 0
        && s.min_cardinalities == 0 && s.max_cardinalities == 0 && s.exact_cardinalities == 0
        && s.functional_role_axioms == 0 && s.inverse_functional_role_axioms == 0
        && s.unions == 0 && s.complements == 0 && s.universals == 0 && s.has_self == 0
}

fn source_locality_requested() -> bool {
    std::env::var_os("KM_INCREMENTAL_SOURCE_LOCALITY").is_some()
        && !crate::tableau::ht_lean_certification_requested()
}

/// Independently reparse the admitted source and require exact TBox metadata.
/// The strict axiom inventory excludes constraints that the source locality
/// theorem does not cover. Named role domains/ranges are checked separately
/// through the typed side key; the complete RBox must remain unchanged.
fn positive_source_coverage(source: &str, frontend: &FrontendResult) -> bool {
    use crate::frontend::{iri::IriRegistry, normalise::nnf, parse, sexpr::Node, syntax::Axiom};
    use crate::json_io::{SourceAxiomKind, SourceAxiomMeta};
    if source.len() > 8 * 1024 * 1024 || !positive_bridge_activation_profile(frontend) {
        return false;
    }
    fn expanded(node: &Node<'_>) -> bool {
        match node {
            Node::Atom(name) => name.starts_with('<') && name.ends_with('>'),
            Node::List("Annotation", _) => true,
            Node::List(_, children) => children.iter().all(expanded),
        }
    }
    let mut admitted = true;
    let mut registry = IriRegistry::new();
    let ontology = parse::parse_axioms_observed(&mut registry, source, |node| {
        let allowed = match node {
            Node::Atom(name) => name.starts_with('<') && name.ends_with('>'), // ontology/version IRI
            Node::List("Annotation" | "AnnotationAssertion", _) => true,
            Node::List("Declaration", args) => matches!(parse::strip_annotations(args).as_slice(),
                [Node::List("Class" | "ObjectProperty", _)]) && expanded(node),
            Node::List("SubClassOf" | "EquivalentClasses" | "DisjointClasses"
                | "SubObjectPropertyOf" | "EquivalentObjectProperties" | "InverseObjectProperties"
                | "TransitiveObjectProperty" | "SymmetricObjectProperty" | "AsymmetricObjectProperty"
                | "ReflexiveObjectProperty" | "IrreflexiveObjectProperty" | "DisjointObjectProperties"
                | "ObjectPropertyDomain" | "ObjectPropertyRange", _) => expanded(node),
            _ => false,
        };
        admitted &= allowed;
    });
    let Ok(ontology) = ontology else { return false; };
    if !admitted { return false; }
    let expected: Vec<_> = ontology.tbox().filter_map(|axiom| {
        let (kind,left,right) = match axiom {
            Axiom::SubClassOf(a,b) => (SourceAxiomKind::SubClass,a,b),
            Axiom::EquivalentClasses(a,b) => (SourceAxiomKind::Equivalent,a,b),
            Axiom::DisjointClasses(a,b) => (SourceAxiomKind::Disjoint,a,b),
            _ => return None,
        };
        Some(SourceAxiomMeta { kind,left:nnf(left),right:nnf(right) })
    }).collect();
    expected == frontend.source_axioms
}

/// Rebuild only the active source module. Called after source coverage, fixed
/// RBox, IRI ownership, prior consistency and typed-side equality are checked.
/// The complete current TInput remains the retained state for the next update.
fn classify_positive_source_module(
    source: &str, frontend: &FrontendResult,
    input: &crate::orchestrate::cb_to_ht::TInput, subjects: &[usize],
) -> Option<crate::konclude_ht::bridge::BridgedClassification> {
    use crate::frontend::{parse, sexpr::Node, syntax::{Concept, Role}};
    use crate::json_io::SourceAxiomKind;
    use crate::konclude_ht::bridge::{bridged_classify_queries, BridgedClassification};
    if subjects.is_empty() || crate::tableau::ht_lean_certification_requested() { return None; }
    let started = std::time::Instant::now();
    let queries = subjects.iter().map(|id| input.concepts.get(*id).cloned())
        .collect::<Option<Vec<_>>>()?;
    let globals = input.role_domains.iter().chain(&input.role_ranges)
        .map(|(_,id)| input.concepts.get(*id).cloned()).collect::<Option<Vec<_>>>()?;
    let selected = crate::incremental_activation::source_module_indices(&input.source_axioms, &queries, &globals)?;
    if selected.len() >= input.source_axioms.len() { return None; }
    fn iri(out: &mut String, name: &str, map: &BTreeMap<String,String>) -> Option<()> {
        out.push('<'); out.push_str(map.get(name)?); out.push('>'); Some(())
    }
    fn role(out: &mut String, value: &Role, map: &BTreeMap<String,String>) -> Option<()> {
        match value {
            Role::Name(name) => iri(out,name,map)?,
            Role::Inverse(name) => {
                out.push_str("ObjectInverseOf("); iri(out,name,map)?; out.push(')');
            },
            Role::Universal => out.push_str("<http://www.w3.org/2002/07/owl#topObjectProperty>"),
        }
        Some(())
    }
    fn concept(out: &mut String, value: &Concept, map: &BTreeMap<String,String>) -> Option<()> {
        match value {
            Concept::Name(name) => iri(out,name,map)?,
            Concept::Top => out.push_str("<http://www.w3.org/2002/07/owl#Thing>"),
            Concept::Bottom => out.push_str("<http://www.w3.org/2002/07/owl#Nothing>"),
            Concept::And(children) => {
                if children.is_empty() { out.push_str("<http://www.w3.org/2002/07/owl#Thing>"); }
                else if children.len() == 1 { concept(out,children.first()?,map)?; }
                else {
                    out.push_str("ObjectIntersectionOf(");
                    for child in children { concept(out,child,map)?; out.push(' '); }
                    out.push(')');
                }
            },
            Concept::Exists(r,filler) => {
                out.push_str("ObjectSomeValuesFrom("); role(out,r,map)?; out.push(' ');
                concept(out,filler,map)?; out.push(')');
            },
            _ => return None,
        }
        Some(())
    }
    fn node(out: &mut String, value: &Node<'_>) {
        match value {
            Node::Atom(atom) => out.push_str(atom),
            Node::List(head,children) => {
                out.push_str(head); out.push('(');
                for child in children { node(out,child); out.push(' '); }
                out.push(')');
            },
        }
    }
    let mut text = String::from("Ontology(\n");
    parse::for_each_ontology_child(source, |value| {
        // Annotations have no logical effect. Removing them also avoids
        // carrying abbreviated annotation IRIs without their prefix prologue.
        if !matches!(value, Node::List("SubClassOf" | "EquivalentClasses" | "DisjointClasses"
            | "Annotation" | "AnnotationAssertion", _)) {
            node(&mut text,value); text.push('\n');
        }
        Ok(())
    }).ok()?;
    // Retain the complete public target universe, including implicit classes.
    for &id in &input.queries {
        text.push_str("Declaration(Class(");
        iri(&mut text,input.concepts.get(id)?,&frontend.iri_map)?;
        text.push_str("))\n");
    }
    for &index in &selected {
        let ax = &input.source_axioms[index];
        text.push_str(match ax.kind { SourceAxiomKind::SubClass => "SubClassOf(",
            SourceAxiomKind::Equivalent => "EquivalentClasses(", SourceAxiomKind::Disjoint => "DisjointClasses(" });
        concept(&mut text,&ax.left,&frontend.iri_map)?; text.push(' ');
        concept(&mut text,&ax.right,&frontend.iri_map)?; text.push_str(")\n");
    }
    text.push(')');
    let module_frontend = normalize_selected(&text,"ht_bridge").ok()?;
    let module = crate::orchestrate::race::prepare_incremental_bridge(&module_frontend)?;
    let public_ids = |tin: &crate::orchestrate::cb_to_ht::TInput, f: &FrontendResult| {
        tin.queries.iter().map(|&id| Some((f.iri_map.get(tin.concepts.get(id)?)?.clone(), id)))
            .collect::<Option<BTreeMap<_,_>>>()
    };
    let original_ids = public_ids(input,frontend)?;
    let module_ids = public_ids(&module,&module_frontend)?;
    if original_ids.len() != input.queries.len() || module_ids.len() != module.queries.len()
        || !original_ids.keys().eq(module_ids.keys()) { return None; }
    // Definer numbering and collision-shortened names may change. Cross the
    // module boundary exclusively through full public IRIs.
    let selected_ids = subjects.iter().map(|id| {
        let iri = frontend.iri_map.get(input.concepts.get(*id)?)?;
        module_ids.get(iri).copied()
    }).collect::<Option<Vec<_>>>()?;
    let id_map: HashMap<usize,usize> = module_ids.iter()
        .map(|(iri,id)| (*id,original_ids[iri])).collect();
    let answer = bridged_classify_queries(&module,&selected_ids)?;
    let wanted: BTreeSet<_> = subjects.iter().copied().collect();
    let result = BridgedClassification {
        consistent: answer.consistent,
        unsatisfiable: answer.unsatisfiable.into_iter().filter_map(|id| id_map.get(&id).copied())
            .filter(|id| wanted.contains(id)).collect(),
        subsumptions: answer.subsumptions.into_iter().filter_map(|(a,b)| {
            let a = *id_map.get(&a)?; let b = *id_map.get(&b)?;
            wanted.contains(&a).then_some((a,b))
        }).collect(),
    };
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("bridge incremental module queries={} axioms={}/{} total_s={}",
            subjects.len(), selected.len(), input.source_axioms.len(), started.elapsed().as_secs_f64());
    }
    Some(result)
}

fn validate_incremental_source(source: &str) -> Result<(), String> {
    if crate::frontend::conformance::has_imports(source)? {
        return Err("cannot validate or reason over unresolved owl:imports; provide a self-contained ontology with its complete import closure".into());
    }
    crate::frontend::conformance::check_source(source)?;
    crate::frontend::conformance::check_iri_prefixes(source)?;
    crate::frontend::conformance::check_declarations(source)
}

fn normalize_automatic(source: &str) -> Result<FrontendResult, String> {
    let _guard = crate::routing::EnvironmentGuard::capture();
    std::env::set_var("KM_ROUTE", "auto");
    // Batch classification can discard a certified separable ABox. A retained
    // session needs its typed individuals and assertions to apply later edits.
    std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
    crate::frontend::ofn_to_clauses(source).map_err(|error| error.0)
}

fn normalize_selected(source: &str, route: &str) -> Result<FrontendResult, String> {
    let _guard = crate::routing::EnvironmentGuard::capture();
    let selected = route
        .parse::<crate::routing::Route>()
        .map_err(|error| format!("invalid selected incremental route {route:?}: {error}"))?;
    selected.apply_environment();
    std::env::set_var("KM_ROUTE", route);
    std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
    crate::frontend::ofn_to_clauses(source).map_err(|error| error.0)
}

fn published_subclass_pair(clause: &JClause) -> Option<(&str, &str)> {
    match (clause.body.as_slice(), clause.head.as_slice()) {
        (
            [JAtom::Concept {
                concept: subject,
                term: JTerm::Var { name: body_var },
            }],
            [JAtom::Concept {
                concept: object,
                term: JTerm::Var { name: head_var },
            }],
        ) if body_var == head_var => Some((subject, object)),
        _ => None,
    }
}

/// Whether a normalized named-class inclusion is already present in the
/// published exact taxonomy. This is a semantic redundancy check, not merely
/// a duplicate-clause check; it also covers inclusions from an unsatisfiable
/// class. Internal definers are deliberately rejected.
fn published_subclass_entailment(
    frontend: &FrontendResult,
    classification: &Classification,
    clause: &JClause,
) -> bool {
    let Some((subject, object)) = published_subclass_pair(clause) else {
        return false;
    };
    if !frontend.declared.iter().any(|name| name == subject)
        || !frontend.declared.iter().any(|name| name == object)
    {
        return false;
    }
    let public = |name: &str| {
        frontend
            .iri_map
            .get(name)
            .map_or_else(|| name.to_string(), Clone::clone)
    };
    let subject = public(subject);
    let object = public(object);
    subject == object
        || classification.unsatisfiable.contains(&subject)
        || classification.subsumptions.contains(&[subject, object])
}

fn classify_source_exact(source: &str) -> Result<Classification, String> {
    let path = crate::orchestrate::tmpfile::TempPath::new(".ofn");
    std::fs::write(path.path(), source).map_err(|error| error.to_string())?;
    let _guard = crate::routing::EnvironmentGuard::capture();
    std::env::set_var("KM_ROUTE", "auto");
    let cfg = Config::from_env();
    crate::orchestrate::classify_with_abbrev(&cfg, path.path())
        .map(|(classification, _)| classification)
        .map_err(|error| error.to_string())
}

fn classify_source_selected(source: &str, route: &str) -> Result<Classification, String> {
    let path = crate::orchestrate::tmpfile::TempPath::new(".ofn");
    std::fs::write(path.path(), source).map_err(|error| error.to_string())?;
    let _guard = crate::routing::EnvironmentGuard::capture();
    let selected = route
        .parse::<crate::routing::Route>()
        .map_err(|error| format!("invalid selected incremental route {route:?}: {error}"))?;
    selected.apply_environment();
    std::env::set_var("KM_ROUTE", route);
    // The session selected this route itself (the source is always routed
    // automatically); it is not a caller's forced route.
    let _internal = crate::orchestrate::InternalRoute::enter();
    let cfg = Config::from_env();
    crate::orchestrate::classify_with_abbrev(&cfg, path.path())
        .map(|(classification, _)| classification)
        .map_err(|error| error.to_string())
}

fn with_route_environment<T>(route: &str, operation: impl FnOnce() -> T) -> Result<T, String> {
    let _guard = crate::routing::EnvironmentGuard::capture();
    let route = route
        .parse::<crate::routing::Route>()
        .map_err(|error| format!("invalid selected incremental route {route:?}: {error}"))?;
    route.apply_environment();
    Ok(operation())
}

fn clause_delta(
    old: &[JClause],
    ids: &[ClauseId],
    new: &[JClause],
) -> (Vec<ClauseId>, Vec<JClause>) {
    debug_assert_eq!(old.len(), ids.len());
    // Match duplicate occurrences by their stable old order. A linear scan for
    // every candidate clause made a no-op transaction quadratic on large OWL
    // sources, which defeats an incremental API before saturation begins.
    let mut available: HashMap<&JClause, VecDeque<usize>> = HashMap::new();
    for (index, clause) in old.iter().enumerate() {
        available.entry(clause).or_default().push_back(index);
    }
    let mut used = vec![false; old.len()];
    let mut additions = Vec::new();
    for clause in new {
        if let Some(index) = available.get_mut(clause).and_then(VecDeque::pop_front) {
            used[index] = true;
        } else {
            additions.push(clause.clone());
        }
    }
    let removals = ids
        .iter()
        .enumerate()
        .filter_map(|(index, id)| (!used[index]).then_some(*id))
        .collect();
    (removals, additions)
}

fn clause_change_counts(old: &[JClause], new: &[JClause]) -> (usize, usize) {
    let ids: Vec<ClauseId> = (0..old.len() as ClauseId).collect();
    let (removed, added) = clause_delta(old, &ids, new);
    (removed.len(), added.len())
}

fn sequence_change_counts<T: PartialEq>(old: &[T], new: &[T]) -> (usize, usize) {
    let mut used = vec![false; old.len()];
    let mut additions = 0;
    for candidate in new {
        if let Some(index) = old
            .iter()
            .enumerate()
            .find_map(|(index, item)| (!used[index] && item == candidate).then_some(index))
        {
            used[index] = true;
        } else {
            additions += 1;
        }
    }
    (used.iter().filter(|used| !**used).count(), additions)
}

fn map_incremental_result(
    frontend: &FrontendResult,
    result: crate::incremental::IncrementalResult,
) -> Classification {
    let named: BTreeSet<&str> = frontend.named.iter().map(String::as_str).collect();
    let asserted: BTreeSet<&str> = frontend
        .asserted_classes
        .iter()
        .map(String::as_str)
        .collect();
    let is_internal = |name: &str| {
        !named.contains(name) && crate::orchestrate::cb_to_ht::is_internal(name)
    };
    let mapped = |name: &str| {
        frontend
            .iri_map
            .get(name)
            .map_or_else(|| name.to_string(), Clone::clone)
    };
    let mut subsumptions = BTreeSet::new();
    let mut unsatisfiable = BTreeSet::new();
    let mut asserted_unsat = false;
    for (subject, supers) in result.subsumptions {
        if is_internal(&subject) {
            if asserted.contains(subject.as_str())
                && supers.iter().any(|superclass| is_bottom(superclass))
            {
                asserted_unsat = true;
            }
            continue;
        }
        for superclass in supers {
            if is_bottom(&superclass) {
                unsatisfiable.insert(mapped(&subject));
                asserted_unsat |= asserted.contains(subject.as_str());
            } else if !is_internal(&superclass) && subject != superclass {
                subsumptions.insert([mapped(&subject), mapped(&superclass)]);
            }
        }
    }
    // Source prechecks can certify a global ABox clash that is not represented
    // in a retained backend's taxonomy clauses. Preserve that verdict just as
    // the ordinary classification supervisor does before invoking its worker.
    let source_abox_inconsistent = frontend.abox_inconsistent || asserted_unsat;
    Classification {
        approximate: None,
        consistent: !result.inconsistent && !source_abox_inconsistent,
        subsumptions: if source_abox_inconsistent {
            Vec::new()
        } else {
            subsumptions.into_iter().collect()
        },
        unsatisfiable: if source_abox_inconsistent {
            Vec::new()
        } else {
            unsatisfiable.into_iter().collect()
        },
        // Source axioms the frontend could not represent are published like
        // the worker's dropped clauses (an inconsistency stays exact).
        dropped: result.dropped
            + if !result.inconsistent && !source_abox_inconsistent {
                frontend.dropped_source_axioms.values().sum::<u64>() as usize
            } else {
                0
            },
    }
}

/// Update a public taxonomy whose exact correspondence with `old` was checked
/// at seeding (or established by a previous full mapping). All mapping inputs
/// must remain identical. Declining leaves the public result untouched.
fn update_mapped_incremental_result(
    before: &FrontendResult, after: &FrontendResult,
    old: &crate::incremental::IncrementalResult, new: &crate::incremental::IncrementalResult,
    public: &mut Classification,
) -> bool {
    if !public.consistent || old.inconsistent || new.inconsistent
        || public.dropped != 0 || old.dropped != 0 || new.dropped != 0
        || !old.unresolved.is_empty() || !new.unresolved.is_empty()
        || before.iri_map != after.iri_map || before.named != after.named
        || before.asserted_classes != after.asserted_classes
        || before.abox_inconsistent != after.abox_inconsistent
        || after.profile.inert_role_abox_probe_candidate {
        return false;
    }
    let mapped = |name: &str| after.iri_map.get(name).cloned().unwrap_or_else(|| name.to_owned());
    let mut changed = std::collections::HashSet::new();
    for (subject, supers) in &old.subsumptions {
        if new.subsumptions.get(subject) != Some(supers) { changed.insert(mapped(subject)); }
    }
    for subject in new.subsumptions.keys() {
        if !old.subsumptions.contains_key(subject) { changed.insert(mapped(subject)); }
    }
    if changed.is_empty() { return true; }
    // Recompute every row with a changed public identity, including aliases.
    // This avoids assuming the internal-to-public map is injective.
    let rows = new.subsumptions.iter().filter(|(subject, _)| {
        let name = after.iri_map.get(subject.as_str()).map(String::as_str).unwrap_or(subject);
        changed.contains(name)
    }).map(|(subject, supers)| (subject.clone(), supers.clone())).collect();
    let delta = map_incremental_result(after, crate::incremental::IncrementalResult {
        subsumptions: rows, inconsistent: false, dropped: 0, unresolved: Vec::new(),
    });
    // A newly unsatisfiable asserted individual class makes the entire result
    // inconsistent, so retain the established full-publication path for it.
    if !delta.consistent { return false; }
    public.subsumptions.retain(|pair| !changed.contains(&pair[0]));
    public.unsatisfiable.retain(|name| !changed.contains(name));
    public.subsumptions.extend(delta.subsumptions);
    public.subsumptions.sort_unstable(); public.subsumptions.dedup();
    public.unsatisfiable.extend(delta.unsatisfiable);
    public.unsatisfiable.sort_unstable(); public.unsatisfiable.dedup();
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("source incremental publication changed_public_rows={} total_rows={}",
            changed.len(), new.subsumptions.len());
    }
    true
}

fn map_el_result(frontend: &FrontendResult, result: crate::elcomplete::ElResult) -> Classification {
    map_incremental_result(
        frontend,
        crate::incremental::IncrementalResult::from_el(result),
    )
}

/// Reconstruct the bridge's internal query-row representation from an exact
/// automatic classification. The public result is authoritative; generated
/// concepts are deliberately left as empty, unpublished rows until a later
/// affected-subject bridge probe rebuilds them.
fn bridge_seed_result(
    frontend: &FrontendResult,
    input: &crate::orchestrate::cb_to_ht::TInput,
    classification: &Classification,
) -> Option<crate::incremental::IncrementalResult> {
    if classification.dropped != 0 {
        return None;
    }
    let public_to_local: HashMap<&str, &str> = frontend
        .iri_map
        .iter()
        .map(|(local, public)| (public.as_str(), local.as_str()))
        .collect();
    let query_names: BTreeSet<String> = input
        .queries
        .iter()
        .filter_map(|query| input.concepts.get(*query).cloned())
        .collect();
    let mut rows: BTreeMap<String, BTreeSet<String>> = query_names
        .iter()
        .cloned()
        .map(|query| (query, BTreeSet::new()))
        .collect();
    let local = |name: &str| {
        public_to_local
            .get(name)
            .copied()
            .unwrap_or(name)
            .to_string()
    };
    for [subject, superclass] in &classification.subsumptions {
        let subject = local(subject);
        if query_names.contains(&subject) {
            rows.entry(subject).or_default().insert(local(superclass));
        }
    }
    for subject in &classification.unsatisfiable {
        let subject = local(subject);
        if query_names.contains(&subject) {
            rows.entry(subject)
                .or_default()
                .insert("owl:Nothing".into());
        }
    }
    Some(crate::incremental::IncrementalResult {
        subsumptions: rows
            .into_iter()
            .map(|(subject, supers)| (subject, supers.into_iter().collect()))
            .collect(),
        inconsistent: !classification.consistent,
        dropped: 0,
        unresolved: Vec::new(),
    })
}

fn is_bottom(name: &str) -> bool {
    name == "owl:Nothing" || name == "http://www.w3.org/2002/07/owl#Nothing" || name == "\u{22a5}"
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum SourceCommand {
    Init {
        functional_syntax: String,
        #[serde(default)]
        unknown_datatypes: Option<String>,
        #[serde(default)]
        lenient: Option<bool>,
    },
    // `base_revision` (row-delta request) is accepted and ignored: this session always
    // publishes the complete answer.
    Replace {
        functional_syntax: String,
        #[serde(default)]
        base_revision: Option<u64>,
        #[serde(default)]
        unknown_datatypes: Option<String>,
        #[serde(default)]
        lenient: Option<bool>,
    },
    Classify,
    Stats,
}

fn apply_session_unknown_datatypes(mode: Option<&str>) -> Result<(), String> {
    match mode {
        None => Ok(()),
        Some("strict") => {
            std::env::remove_var("KM_UNKNOWN_DATATYPES");
            Ok(())
        }
        Some("free") => {
            std::env::set_var("KM_UNKNOWN_DATATYPES", "free");
            Ok(())
        }
        Some(other) => Err(format!("unknown_datatypes takes strict or free, got {other:?}")),
    }
}

fn apply_session_lenient(lenient: Option<bool>) {
    if let Some(flag) = lenient {
        if flag {
            std::env::set_var("KM_LENIENT", "1");
        } else {
            std::env::remove_var("KM_LENIENT");
        }
    }
}

pub fn run_jsonl_session<R: BufRead, W: Write>(reader: R, mut writer: W) -> std::io::Result<()> {
    // This public serializer is also callable without the guarded CLI.
    if ["KM_CLASSIFICATION_CHECK", "KM_FINITE_COVER_CHECK"].iter()
        .any(|flag| std::env::var(flag).as_deref() == Ok("1"))
    {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied,
            "Strict classification checking: the legacy source session does not certify original-source publication; no answer published"));
    }
    let mut session: Option<SourceIncrementalClassifier> = None;
    for line in reader.lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        let response = match serde_json::from_str::<SourceCommand>(&line) {
            Ok(SourceCommand::Init { functional_syntax, unknown_datatypes, lenient }) => {
                let _synth_root = crate::frontend::synthetic::enter_fresh();
                let _env_guard = crate::routing::EnvironmentGuard::capture();
                apply_session_lenient(lenient);
                match apply_session_unknown_datatypes(unknown_datatypes.as_deref())
                    .and_then(|()| {
                        let (rewritten, notes) = if crate::frontend::lenient::enabled() {
                            crate::frontend::lenient::rewrite_source(&functional_syntax)?
                        } else {
                            (std::borrow::Cow::Borrowed(functional_syntax.as_str()), Vec::new())
                        };
                        crate::frontend::lenient::set_published_notes(notes);
                        SourceIncrementalClassifier::new(&rewritten)
                    })
                {
                    Ok(classifier) => {
                        let response = session_response("init", &classifier, None);
                        session = Some(classifier);
                        response
                    }
                    Err(error) => error_response("init", error),
                }
            }
            Ok(SourceCommand::Replace { functional_syntax, unknown_datatypes, lenient, .. }) => match session.as_mut() {
                Some(classifier) => {
                    let _synth_root = crate::frontend::synthetic::enter_fresh();
                    let _env_guard = crate::routing::EnvironmentGuard::capture();
                    apply_session_lenient(lenient);
                    match apply_session_unknown_datatypes(unknown_datatypes.as_deref())
                        .and_then(|()| {
                            let (rewritten, notes) = if crate::frontend::lenient::enabled() {
                                crate::frontend::lenient::rewrite_source(&functional_syntax)?
                            } else {
                                (std::borrow::Cow::Borrowed(functional_syntax.as_str()), Vec::new())
                            };
                            crate::frontend::lenient::set_published_notes(notes);
                            classifier.replace_source(&rewritten)
                        })
                    {
                        Ok(receipt) => session_response("replace", classifier, Some(receipt)),
                        Err(error) => error_response("replace", error),
                    }
                }
                None => error_response("replace", "session is not initialised"),
            },
            Ok(SourceCommand::Classify) => match session.as_ref() {
                Some(classifier) => session_response("classify", classifier, None),
                None => error_response("classify", "session is not initialised"),
            },
            Ok(SourceCommand::Stats) => match session.as_ref() {
                Some(classifier) => json!({
                    "status": "ok",
                    "op": "stats",
                    "revision": classifier.revision(),
                    "route": classifier.route(),
                    "retained_backend": classifier.retained_backend(),
                }),
                None => error_response("stats", "session is not initialised"),
            },
            Err(error) => error_response("parse", error.to_string()),
        };
        serde_json::to_writer(&mut writer, &response)
            .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))?;
        writer.write_all(b"\n")?;
        writer.flush()?;
    }
    Ok(())
}

fn session_response(
    op: &str,
    classifier: &SourceIncrementalClassifier,
    receipt: Option<SourceIncrementalReceipt>,
) -> Value {
    let mut result = serde_json::to_value(classifier.classification()).unwrap_or(Value::Null);
    let notes = crate::frontend::lenient::published_notes();
    if !notes.is_empty() {
        if let Value::Object(ref mut map) = result {
            map.insert("lenient".to_string(), serde_json::to_value(notes).unwrap_or(Value::Null));
        }
    }
    json!({
        "status": "ok",
        "op": op,
        "revision": classifier.revision(),
        "route": classifier.route(),
        "retained_backend": classifier.retained_backend(),
        "receipt": receipt,
        "result": result,
    })
}

fn error_response(op: &str, error: impl Into<String>) -> Value {
    json!({"status": "error", "op": op, "error": error.into()})
}

#[cfg(test)]
mod tests {
    use super::{
        bridge_seed_result, clause_delta, map_incremental_result, normalize_automatic,
        run_jsonl_session, SourceIncrementalClassifier,
    };
    use crate::incremental::ChangeStrategy;
    use crate::json_io::{JAtom, JClause, JTerm};
    use crate::orchestrate::cb_to_ht::TInput;
    use crate::orchestrate::Classification;


    #[test]
    fn publication_delta_matches_full_mapping_across_row_edits_and_aliases() {
        let _test_env = crate::test_env::write();
        let _lock = lock_environment();
        let mut frontend = super::normalize_selected(
            "Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)))",
            "ht_bridge",
        ).unwrap();
        frontend.named = vec!["A".into(), "Alias".into(), "B".into()];
        frontend.iri_map = [("A".into(), "urn:A".into()),
            ("Alias".into(), "urn:A".into()), ("B".into(), "urn:B".into())]
            .into_iter().collect();
        let result = |mask: usize| {
            let mut rows = std::collections::BTreeMap::new();
            for (bit, subject, target) in [(0, "A", "B"), (1, "Alias", "B"),
                (2, "A", "owl:Nothing"), (3, "B", "A"), (4, "__hidden", "B")] {
                if mask & (1 << bit) != 0 {
                    rows.entry(subject.to_owned()).or_insert_with(Vec::new).push(target.to_owned());
                }
            }
            crate::incremental::IncrementalResult {
                subsumptions: rows, inconsistent: false, dropped: 0, unresolved: vec![],
            }
        };
        for old_mask in 0..32 {
            for new_mask in 0..32 {
                let old = result(old_mask);
                let new = result(new_mask);
                let mut public = map_incremental_result(&frontend, old.clone());
                assert!(super::update_mapped_incremental_result(
                    &frontend, &frontend, &old, &new, &mut public));
                assert_eq!(public, map_incremental_result(&frontend, new),
                    "old={old_mask} new={new_mask}");
            }
        }
    }

    #[test]
    fn publication_delta_declines_changed_mapping_and_inexact_results_without_mutation() {
        let _test_env = crate::test_env::write();
        let _lock = lock_environment();
        let mut frontend = super::normalize_selected(
            "Ontology(Declaration(Class(<urn:A>)))", "ht_bridge").unwrap();
        frontend.named = vec!["A".into()];
        frontend.iri_map = [("A".into(), "urn:A".into())].into_iter().collect();
        let old = crate::incremental::IncrementalResult {
            subsumptions: [("A".into(), vec![])].into_iter().collect(),
            inconsistent: false, dropped: 0, unresolved: vec![],
        };
        for variant in 0..8 {
            let mut after = super::normalize_selected(
                "Ontology(Declaration(Class(<urn:A>)))", "ht_bridge").unwrap();
            after.named = frontend.named.clone();
            after.iri_map = frontend.iri_map.clone();
            let mut new = old.clone();
            match variant {
                0 => { after.iri_map.insert("A".into(), "urn:changed".into()); },
                1 => after.named.push("B".into()),
                2 => after.asserted_classes.push("A".into()),
                3 => after.abox_inconsistent = true,
                4 => new.inconsistent = true,
                5 => new.dropped = 1,
                6 => new.unresolved.push("A".into()),
                7 => { frontend.asserted_classes.push("A".into());
                    after.asserted_classes = frontend.asserted_classes.clone();
                    new.subsumptions.insert("A".into(), vec!["owl:Nothing".into()]); },
                _ => unreachable!(),
            }
            let initial = map_incremental_result(&frontend, old.clone());
            let mut public = initial.clone();
            assert!(!super::update_mapped_incremental_result(
                &frontend, &after, &old, &new, &mut public), "variant={variant}");
            assert_eq!(public, initial);
            if variant == 7 { assert!(!map_incremental_result(&after, new).consistent); }
        }
    }

    #[test]
    fn source_locality_coverage_rejects_missing_metadata_and_hidden_constraints() {
        let _test_env = crate::test_env::write();
        let _lock=lock_environment();
        let source="Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>))
            Declaration(ObjectProperty(<urn:r>)) SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>)))";
        let mut frontend=super::normalize_selected(source,"ht_bridge").unwrap();
        assert!(super::positive_source_coverage(source,&frontend));
        let extra=source.replacen("Ontology(","Ontology(HasKey(<urn:A> (<urn:r>) ()) ",1);
        assert!(!super::positive_source_coverage(&extra,&frontend));
        let prefixed=source.replace("<urn:A>",":A");
        assert!(!super::positive_source_coverage(&prefixed,&frontend));
        frontend.source_axioms.pop();
        assert!(!super::positive_source_coverage(source,&frontend));
    }

    #[test]
    fn source_locality_reuses_rows_across_definer_churn_with_exact_fresh_answers() {
        let _test_env = crate::test_env::write();
        let _lock=lock_environment();
        let declarations="Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>))
            Declaration(Class(<urn:C>)) Declaration(Class(<urn:X>)) Declaration(Class(<urn:Y>))
            Declaration(ObjectProperty(<urn:r>)) Declaration(ObjectProperty(<urn:s>))
            InverseObjectProperties(<urn:r> <urn:s>)";
        let axioms="SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>))
            SubClassOf(ObjectSomeValuesFrom(<urn:r> <urn:B>) <urn:C>) SubClassOf(<urn:X> <urn:Y>)";
        let old=format!("Ontology({declarations} {axioms})");
        let new=format!("Ontology({declarations} SubClassOf(<urn:X> ObjectSomeValuesFrom(<urn:s> <urn:Y>)) {axioms})");
        super::with_route_environment("ht_bridge",|| {
            let before=super::normalize_selected(&old,"ht_bridge").unwrap();
            let after=super::normalize_selected(&new,"ht_bridge").unwrap();
            assert!(super::positive_source_coverage(&old,&before));
            assert!(super::positive_source_coverage(&new,&after));
            assert_eq!(before.rbox,after.rbox);
            assert_eq!(before.iri_map,after.iri_map);
            assert_ne!(before.definers,after.definers);
            let prepare=|f:&crate::frontend::FrontendResult|
                crate::orchestrate::race::prepare_incremental_bridge(f).unwrap();
            let classifier=crate::incremental_ht::IncrementalBridgeClassifier::new_typed(
                &before.clauses,prepare(&before)).unwrap();
            let ids=(0..before.clauses.len() as u64).collect::<Vec<_>>();
            let (removed,added)=clause_delta(&before.clauses,&ids,&after.clauses);
            let mut changed:Vec<_>=removed.iter().map(|id|before.clauses[*id as usize].clone()).collect();
            changed.extend(added);
            let (updated,stats)=classifier.updated_typed_with_source_activation(
                &after.clauses,&changed,crate::incremental_ht::HtChangeKind::Replacement,
                prepare(&after),false,true).unwrap();
            let fresh=crate::incremental_ht::IncrementalBridgeClassifier::new_typed(
                &after.clauses,prepare(&after)).unwrap();
            assert!(stats.reused_queries>0);
            assert!(stats.rebuilt_queries>0);
            let actual=map_incremental_result(&after,updated.result());
            let expected=map_incremental_result(&after,fresh.result());
            assert_eq!(actual.subsumptions,expected.subsumptions);
            assert_eq!(actual.unsatisfiable,expected.unsatisfiable);
            assert_eq!(actual.consistent,expected.consistent);
            let mut module_used = false;
            let (with_module, _) = classifier.updated_typed_with_source_module(
                &after.clauses,&changed,crate::incremental_ht::HtChangeKind::Replacement,
                prepare(&after),false,true, |input, subjects| {
                    let result = super::classify_positive_source_module(&new,&after,input,subjects);
                    assert!(result.is_some(), "small exact module should classify");
                    module_used = true;
                    result
                }).unwrap();
            assert!(module_used);
            let actual = map_incremental_result(&after,with_module.result());
            assert_eq!(actual.subsumptions,expected.subsumptions);
            assert_eq!(actual.unsatisfiable,expected.unsatisfiable);
            assert_eq!(actual.consistent,expected.consistent);
            classifier.updated_typed_with_source_module(
                &after.clauses,&changed,crate::incremental_ht::HtChangeKind::Replacement,
                prepare(&after),false,false, |_, _| panic!("module called without source coverage")).unwrap();
        }).unwrap();
    }

    #[test]
    fn source_module_preserves_role_background_and_full_iri_collisions() {
        let _test_env = crate::test_env::write();
        let _lock=lock_environment();
        let declarations = ["urn:A","other:A","urn:B","urn:C","urn:D","urn:E","urn:U","urn:V"]
            .iter().map(|iri| format!("Declaration(Class(<{iri}>))")).collect::<Vec<_>>().join(" ");
        let source=format!("Ontology({declarations}
            Declaration(ObjectProperty(<urn:r>)) Declaration(ObjectProperty(<urn:s>))
            Declaration(ObjectProperty(<urn:t>)) Declaration(ObjectProperty(<urn:ri>))
            InverseObjectProperties(<urn:r> <urn:ri>)
            SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:t>)
            ObjectPropertyDomain(<urn:r> <urn:D>) ObjectPropertyRange(<urn:r> <urn:B>)
            SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>))
            SubClassOf(<urn:B> ObjectSomeValuesFrom(<urn:s> <urn:C>))
            SubClassOf(ObjectSomeValuesFrom(<urn:t> <urn:C>) <urn:E>)
            SubClassOf(<other:A> <urn:U>) SubClassOf(<urn:U> <urn:V>))");
        super::with_route_environment("ht_bridge",|| {
            let frontend=super::normalize_selected(&source,"ht_bridge").unwrap();
            assert!(super::positive_source_coverage(&source,&frontend));
            let input=crate::orchestrate::race::prepare_incremental_bridge(&frontend).unwrap();
            let subject=*input.queries.iter().find(|id| frontend.iri_map.get(&input.concepts[**id])
                .is_some_and(|iri| iri=="urn:A")).unwrap();
            let partial=super::classify_positive_source_module(&source,&frontend,&input,&[subject]).unwrap();
            let fresh=crate::konclude_ht::bridge::bridged_classify_queries(&input,&[subject]).unwrap();
            let public:std::collections::HashSet<_>=input.queries.iter().copied().collect();
            let signature=|answer:crate::konclude_ht::bridge::BridgedClassification| {
                (answer.consistent,
                 answer.unsatisfiable.into_iter().filter(|id| *id==subject).collect::<std::collections::BTreeSet<_>>(),
                 answer.subsumptions.into_iter().filter(|(a,b)| *a==subject && public.contains(b))
                    .collect::<std::collections::BTreeSet<_>>())
            };
            assert_eq!(signature(partial),signature(fresh));
        }).unwrap();
    }

    #[test]
    fn partial_bridge_update_keeps_unaffected_role_chain_entailments() {
        let _test_env = crate::test_env::write();
        let _lock = lock_environment();
        let axioms = "Declaration(Class(<urn:test:A>)) Declaration(Class(<urn:test:B>)) Declaration(Class(<urn:test:C>))
            Declaration(Class(<urn:test:X>)) Declaration(Class(<urn:test:Y>))
            Declaration(ObjectProperty(<urn:test:r>)) Declaration(ObjectProperty(<urn:test:s>)) Declaration(ObjectProperty(<urn:test:t>))
            InverseObjectProperties(<urn:test:s> <urn:test:t>)
            SubObjectPropertyOf(ObjectPropertyChain(<urn:test:r> <urn:test:r>) <urn:test:s>)
            SubClassOf(<urn:test:A> ObjectSomeValuesFrom(<urn:test:r> ObjectSomeValuesFrom(<urn:test:r> <urn:test:B>)))
            SubClassOf(ObjectSomeValuesFrom(<urn:test:s> <urn:test:B>) <urn:test:C>)
            SubClassOf(<urn:test:X> <urn:test:Y>)";
        let old = format!("Ontology({axioms})");
        let new = format!("Ontology({axioms} SubClassOf(<urn:test:X> <urn:test:C>))");
        super::with_route_environment("ht_bridge", || {
            let before = super::normalize_selected(&old, "ht_bridge").unwrap();
            let after = super::normalize_selected(&new, "ht_bridge").unwrap();
            assert!(super::positive_bridge_activation_profile(&before));
            assert!(super::positive_bridge_activation_profile(&after));
            let prepare = |f: &crate::frontend::FrontendResult|
                crate::orchestrate::race::prepare_incremental_bridge(f).unwrap();
            let classifier = crate::incremental_ht::IncrementalBridgeClassifier::new_typed(
                &before.clauses, prepare(&before)).unwrap();
            let ids = (0..before.clauses.len() as u64).collect::<Vec<_>>();
            let (removed, added) = clause_delta(&before.clauses, &ids, &after.clauses);
            let mut changed: Vec<_> = removed.iter()
                .map(|id| before.clauses[*id as usize].clone()).collect();
            changed.extend(added);
            let (updated, stats) = classifier.updated_typed_with_activation(
                &after.clauses, &changed, crate::incremental_ht::HtChangeKind::Replacement,
                prepare(&after), true).unwrap();
            let fresh = crate::incremental_ht::IncrementalBridgeClassifier::new_typed(
                &after.clauses, prepare(&after)).unwrap();
            let actual = map_incremental_result(&after, updated.result());
            let expected = map_incremental_result(&after, fresh.result());
            assert!(stats.reused_queries > 0);
            assert!(expected.subsumptions.contains(&["urn:test:A".into(), "urn:test:C".into()]));
            assert_eq!(actual.subsumptions, expected.subsumptions);
            assert_eq!(actual.unsatisfiable, expected.unsatisfiable);
            assert_eq!(actual.consistent, expected.consistent);
        }).unwrap();
    }

    fn lock_environment() -> crate::test_env::EnvGuard {
        crate::test_env::write()
    }

    fn fact(name: &str) -> JClause {
        JClause {
            body: Vec::new(),
            head: vec![JAtom::Concept {
                concept: name.to_string(),
                term: JTerm::Var { name: "x".into() },
            }],
        }
    }

    #[test]
    fn invalid_source_replacement_preserves_the_existing_session() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let valid = "Prefix(:=<urn:test:>) Ontology(Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B))";
        let invalid = "Prefix(:=<urn:test:>) Ontology(SubClassOf(:A :B))";
        assert!(SourceIncrementalClassifier::new(invalid).err().unwrap().contains("no matching declaration"));
        let mut session = SourceIncrementalClassifier::new(valid).unwrap();
        let before = session.classification().clone();
        let revision = session.revision();
        for source in [invalid, "Ontology(Import(<urn:unresolved>))"] {
            assert!(session.replace_source(source).is_err());
            assert_eq!(session.revision(), revision);
            assert_eq!(session.classification(), &before);
        }
    }

    #[test]
    fn direct_abox_clash_is_preserved_across_source_revisions() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let consistent = r#"Ontology(
Declaration(Class(<http://example.org/A>)) Declaration(Class(<http://example.org/B>)) Declaration(Class(<http://example.org/C>))
DisjointClasses(<http://example.org/A> <http://example.org/B>)
SubClassOf(<http://example.org/A> <http://example.org/C>)
ClassAssertion(<http://example.org/A> <http://example.org/a>)
)"#;
        let inconsistent = r#"Ontology(
Declaration(Class(<http://example.org/A>)) Declaration(Class(<http://example.org/B>)) Declaration(Class(<http://example.org/C>))
DisjointClasses(<http://example.org/A> <http://example.org/B>)
SubClassOf(<http://example.org/A> <http://example.org/C>)
ClassAssertion(<http://example.org/A> <http://example.org/a>)
ClassAssertion(<http://example.org/B> <http://example.org/a>)
)"#;
        let fresh = SourceIncrementalClassifier::new(inconsistent).unwrap();
        assert!(fresh.frontend.abox_inconsistent);
        assert!(!fresh.classification().consistent);
        assert!(fresh.classification().subsumptions.is_empty());
        // A revision with assertions gets the answer of a complete run.
        let complete = super::classify_source_exact(inconsistent).unwrap();
        assert_eq!(fresh.classification(), &complete);
        let mut session = SourceIncrementalClassifier::new(consistent).unwrap();
        let initial = session.classification().clone();
        assert!(initial.consistent);
        assert!(!initial.subsumptions.is_empty());
        session.replace_source(inconsistent).unwrap();
        assert!(!session.classification().consistent);
        assert_eq!(session.classification(), &complete);
        session.replace_source(consistent).unwrap();
        assert_eq!(session.classification(), &initial);
    }

    fn compact_general_ht_source(extended: bool) -> String {
        let mut source = String::from(
            r#"Prefix(:=<http://example.org/general-incremental#>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:N))
 Declaration(Class(:X)) Declaration(Class(:Y))
 Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
"#,
        );
        // The automatic compact-nominal leaf is intentionally profile-gated
        // at corpus scale. Duplicate source occurrences keep this regression
        // cheap in symbols and probes while exercising that real gate.
        for _ in 0..3_997 {
            source.push_str(" SubClassOf(:A :B)\n");
        }
        source.push_str(" EquivalentClasses(:N ObjectOneOf(:a))\n");
        source.push_str(" SubClassOf(:A ObjectUnionOf(:B :C))\n");
        source.push_str(" SubClassOf(:A ObjectUnionOf(:B :C))\n");
        for _ in 0..1_400 {
            source.push_str(" ClassAssertion(:A :a)\n");
        }
        for _ in 0..600 {
            source.push_str(" ObjectPropertyAssertion(:r :a :a)\n");
        }
        if extended {
            source.push_str(" SubClassOf(:X :Y)\n");
        }
        source.push_str(")\n");
        source
    }

    #[test]
    fn multiset_delta_preserves_duplicate_clause_identity() {
        let _test_env = crate::test_env::write();
        let a = fact("A");
        let b = fact("B");
        let (removed, added) = clause_delta(
            &[a.clone(), a.clone(), b.clone()],
            &[7, 8, 9],
            &[a, b.clone(), b],
        );
        assert_eq!(removed, vec![8]);
        assert_eq!(added.len(), 1);
    }

    #[test]
    fn exact_public_bridge_seed_round_trips_through_frontend_names() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let frontend = normalize_automatic(
            r#"Prefix(:=<http://example.org/bridge-seed#>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B))
 SubClassOf(:A :B)
)"#,
        )
        .unwrap();
        let find_named = |suffix: &str| {
            frontend
                .named
                .iter()
                .find(|name| name.ends_with(suffix))
                .cloned()
                .unwrap()
        };
        let local_a = find_named("A");
        let local_b = find_named("B");
        let public_a = frontend
            .iri_map
            .get(&local_a)
            .cloned()
            .unwrap_or_else(|| local_a.clone());
        let public_b = frontend
            .iri_map
            .get(&local_b)
            .cloned()
            .unwrap_or_else(|| local_b.clone());
        let input = TInput {
            concepts: vec![local_a, local_b, "Q_internal".into()],
            queries: vec![0, 1, 2],
            ..TInput::default()
        };
        let exact = Classification {
            approximate: None,
            consistent: true,
            subsumptions: vec![[public_a, public_b]],
            unsatisfiable: Vec::new(),
            dropped: 0,
        };
        let seeded = bridge_seed_result(&frontend, &input, &exact).unwrap();
        assert_eq!(map_incremental_result(&frontend, seeded), exact);
    }

    #[test]
    fn complete_source_el_addition_reuses_the_fixpoint() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Ontology(
 Declaration(Class(<http://example.org/A>))
 Declaration(Class(<http://example.org/B>))
 SubClassOf(<http://example.org/A> <http://example.org/B>)
)"#;
        let after = r#"Ontology(
 Declaration(Class(<http://example.org/A>))
 Declaration(Class(<http://example.org/B>))
 Declaration(Class(<http://example.org/C>))
 SubClassOf(<http://example.org/A> <http://example.org/B>)
 SubClassOf(<http://example.org/B> <http://example.org/C>)
)"#;
        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        assert!(session.retained_backend());
        let receipt = session.replace_source(after).unwrap();
        assert_eq!(receipt.strategy, ChangeStrategy::ElDelta);
        assert!(receipt.meaningful_incremental_update);
        assert!(session.classification().subsumptions.iter().any(|pair| {
            pair == &[
                "http://example.org/A".to_string(),
                "http://example.org/C".to_string(),
            ]
        }));
    }

    #[test]
    fn complete_source_el_removal_rebuilds_and_keeps_an_independent_component() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
 Declaration(Class(:X)) Declaration(Class(:Y))
 SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:X :Y)
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
 Declaration(Class(:X)) Declaration(Class(:Y))
 SubClassOf(:A :B) SubClassOf(:X :Y)
)"#;
        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        let receipt = session.replace_source(after).unwrap();
        assert_eq!(receipt.strategy, ChangeStrategy::ExactRebuild);
        assert_eq!(receipt.reused_subsumptions, 0);
        assert!(!session.classification().subsumptions.iter().any(|pair| {
            pair == &[
                "http://example.org/A".to_string(),
                "http://example.org/C".to_string(),
            ]
        }));
        assert!(session.classification().subsumptions.iter().any(|pair| {
            (pair[0] == "http://example.org/X" || pair[0] == ":X")
                && (pair[1] == "http://example.org/Y" || pair[1] == ":Y")
        }));
    }

    #[test]
    fn jsonl_session_publishes_a_transaction_receipt() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = "Prefix(:=<http://example.org/>)\nOntology(\nDeclaration(Class(:A)) Declaration(Class(:B))\nSubClassOf(:A :B)\n)";
        let after =
            "Prefix(:=<http://example.org/>)\nOntology(\nDeclaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\nSubClassOf(:A :B)\nSubClassOf(:B :C)\n)";
        let commands = format!(
            "{}\n{}\n",
            serde_json::json!({"op": "init", "functional_syntax": before}),
            serde_json::json!({"op": "replace", "functional_syntax": after}),
        );
        let mut output = Vec::new();
        run_jsonl_session(std::io::Cursor::new(commands), &mut output).unwrap();
        let responses: Vec<serde_json::Value> = String::from_utf8(output)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(responses.len(), 2);
        assert_eq!(responses[1]["status"], "ok");
        assert_eq!(responses[1]["receipt"]["revision"], 1);
        assert!(responses[1]["receipt"]["retained_states"].as_u64().unwrap() > 0);
        assert!(
            responses[1]["receipt"]["invalidated_states"]
                .as_u64()
                .unwrap()
                > 0
        );
        assert_eq!(
            responses[1]["receipt"]["meaningful_incremental_update"],
            true
        );
    }

    #[test]
    fn typed_abox_state_never_enters_the_clause_only_adapter() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let source = r#"Ontology(
 Declaration(Class(<http://example.org/A>))
 Declaration(NamedIndividual(<http://example.org/i>))
 ClassAssertion(<http://example.org/A> <http://example.org/i>)
)"#;
        let frontend = super::normalize_automatic(source).unwrap();
        assert!(frontend.profile.source.abox_axioms > 0);
        assert!(!super::clause_state_is_complete(&frontend));
    }

    #[test]
    fn exact_bridge_route_cannot_enter_an_ordinary_ht_or_qo_adapter() {
        let _test_env = crate::test_env::write();
        assert!(!super::generic_ht_adapter_allowed("ht_bridge"));
        for route in ["ht_general", "ht_qo", "certified_card_nominals"] {
            assert!(super::generic_ht_adapter_allowed(route), "{route}");
        }
    }

    #[test]
    fn every_automatic_clause_route_alias_uses_its_complete_retained_core() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let source = r#"Ontology(
 Declaration(Class(<http://example.org/A>))
 Declaration(Class(<http://example.org/B>))
 SubClassOf(<http://example.org/A> <http://example.org/B>)
)"#;
        let mut frontend = normalize_automatic(source).unwrap();

        // These are all route names emitted by the automatic router over the
        // v1.2 ORE corpus whose complete semantics is the normalized clause
        // set.  ELC portfolio names share the retained EL completion adapter;
        // production portfolio names share the retained CB adapter.  The
        // adapter is selected by the clauses, so aliases must never fall back
        // to an ExactBatch session merely because their policy name differs.
        for route in [
            "elc",
            "elc_cert",
            "certified_el_production",
            "production_all",
            "production_all8",
            "production_all1",
            "cb_plain16",
            "cb_absorb16",
            "cb_trigger16",
            "cb_absorb_portfolio16",
            "seq_on",
            "seq_off",
        ] {
            frontend.route = route.to_string();
            assert!(
                super::clause_state_is_complete(&frontend),
                "automatic clause route {route} lost its retained adapter"
            );
        }
    }

    #[test]
    fn positive_el_abox_updates_reuse_typed_completion_state() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let prior_elision = std::env::var_os("KM_NO_SEPARABLE_ABOX_ELISION");
        let terminology = (0..1_000)
            .map(|index| {
                format!("Declaration(Class(<urn:Seed{index}>)) Declaration(Class(<urn:Leaf{index}>)) SubClassOf(<urn:Seed{index}> ObjectSomeValuesFrom(<urn:r> <urn:Leaf{index}>))")
            })
            .collect::<Vec<_>>()
            .join("\n");
        let consistent = format!(
            r#"Ontology(
 Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) Declaration(Class(<urn:C>))
 Declaration(Class(<urn:X>)) Declaration(Class(<urn:Y>))
 Declaration(NamedIndividual(<urn:a>)) Declaration(ObjectProperty(<urn:r>))
 SubClassOf(<urn:A> <urn:B>) DisjointClasses(<urn:B> <urn:C>) SubClassOf(<urn:X> <urn:Y>)
 {terminology}
 ClassAssertion(<urn:A> <urn:a>)
)"#
        );
        let inconsistent = format!(
            r#"Ontology(
 Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) Declaration(Class(<urn:C>))
 Declaration(Class(<urn:X>)) Declaration(Class(<urn:Y>))
 Declaration(NamedIndividual(<urn:a>)) Declaration(ObjectProperty(<urn:r>))
 SubClassOf(<urn:A> <urn:B>) DisjointClasses(<urn:B> <urn:C>) SubClassOf(<urn:X> <urn:Y>)
 {terminology}
 ClassAssertion(<urn:A> <urn:a>) ClassAssertion(<urn:C> <urn:a>)
)"#
        );
        let mut session = SourceIncrementalClassifier::new(&consistent).unwrap();
        assert_eq!(std::env::var_os("KM_NO_SEPARABLE_ABOX_ELISION"), prior_elision);
        assert_eq!(session.route(), "elc");
        assert!(session.retained_backend());
        assert!(matches!(session.backend, super::SourceBackend::PositiveAbox(_)));
        assert!(!session.frontend.nominal_abox.individuals.is_empty());
        assert!(session.classification().consistent);
        let initial = session.classification().clone();

        let addition = session.replace_source(&inconsistent).unwrap();
        assert_eq!(addition.strategy, ChangeStrategy::ElDelta);
        assert!(addition.meaningful_incremental_update);
        assert!(!session.classification().consistent);

        let removal = session.replace_source(&consistent).unwrap();
        assert_eq!(removal.strategy, ChangeStrategy::ExactRebuild);
        assert_eq!(session.classification(), &initial);
        assert_eq!(std::env::var_os("KM_NO_SEPARABLE_ABOX_ELISION"), prior_elision);
    }

    #[test]
    fn automatic_production_portfolio_reuses_its_complete_cb_state() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Ontology(
 Declaration(Class(<http://example.org/A>)) Declaration(Class(<http://example.org/B>)) Declaration(Class(<http://example.org/C>))
 Declaration(Class(<http://example.org/D>))
 SubClassOf(<http://example.org/A>
   ObjectUnionOf(<http://example.org/B> <http://example.org/C>))
 SubClassOf(<http://example.org/B> <http://example.org/D>)
 SubClassOf(<http://example.org/C> <http://example.org/D>)
)"#;
        let after = r#"Ontology(
 Declaration(Class(<http://example.org/A>)) Declaration(Class(<http://example.org/B>)) Declaration(Class(<http://example.org/C>))
 Declaration(Class(<http://example.org/D>)) Declaration(Class(<http://example.org/E>))
 SubClassOf(<http://example.org/A>
   ObjectUnionOf(<http://example.org/B> <http://example.org/C>))
 SubClassOf(<http://example.org/B> <http://example.org/D>)
 SubClassOf(<http://example.org/C> <http://example.org/D>)
 SubClassOf(<http://example.org/B> <http://example.org/E>)
 SubClassOf(<http://example.org/C> <http://example.org/E>)
)"#;
        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.route(), "production_all");
        assert!(session.retained_backend());
        let receipt = session.replace_source(after).unwrap();
        assert_eq!(receipt.strategy, ChangeStrategy::CbDelta);
        assert!(receipt.meaningful_incremental_update);
        assert!(session.classification().subsumptions.iter().any(|pair| {
            pair == &[
                "http://example.org/A".to_string(),
                "http://example.org/E".to_string(),
            ]
        }));
    }

    #[test]
    fn exact_nominal_clause_route_rebuilds_and_matches_fresh() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 EquivalentClasses(:A ObjectOneOf(:a))
 ClassAssertion(:A :b)
 SameIndividual(:a :b)
 SubClassOf(:X :Y) SubClassOf(:Y :Z) SubClassOf(:Z :X)
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 EquivalentClasses(:A ObjectOneOf(:a))
 ClassAssertion(:A :b)
 SameIndividual(:a :b)
 SubClassOf(:X :Y) SubClassOf(:Y :Z) SubClassOf(:Z :X)
 SubClassOf(:X ObjectUnionOf(:Y :Z))
)"#;
        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        // The general policy's nominal default is the certified nominal
        // portfolio; both keep the exact nominal clause route.
        assert!(matches!(session.route(), "nominals" | "certified_nominals"), "{}", session.route());
        assert!(session.retained_backend());

        let receipt = session.replace_source(after).unwrap();
        // Clauses that name an individual are never retained.
        assert_eq!(receipt.strategy, ChangeStrategy::ExactRebuild);
        assert!(!receipt.meaningful_incremental_update);
        assert_eq!(receipt.retained_states, 0);
        let fresh = SourceIncrementalClassifier::new(after).unwrap();
        assert_eq!(session.classification(), fresh.classification());
    }

    #[test]
    fn typed_ht_source_preparation_reuses_unaffected_probes() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))
 Declaration(Class(:E)) Declaration(Class(:F)) Declaration(ObjectProperty(:r))
 TransitiveObjectProperty(:r)
 SubClassOf(:A ObjectAllValuesFrom(:r :B))
 SubClassOf(:D :E)
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))
 Declaration(Class(:E)) Declaration(Class(:F)) Declaration(ObjectProperty(:r))
 TransitiveObjectProperty(:r)
 SubClassOf(:A ObjectAllValuesFrom(:r :B))
 SubClassOf(:D :E)
 SubClassOf(:E :F)
)"#;
        let _guard = crate::routing::EnvironmentGuard::capture();
        crate::routing::Route::HtGeneral.apply_environment();
        let old = crate::frontend::ofn_to_clauses(before).unwrap();
        let new = crate::frontend::ofn_to_clauses(after).unwrap();
        let old_input = crate::orchestrate::race::prepare_incremental_ht(&old).unwrap();
        let new_input = crate::orchestrate::race::prepare_incremental_ht(&new).unwrap();
        let classifier =
            crate::incremental_ht::IncrementalHtClassifier::new_typed(&old.clauses, old_input)
                .unwrap();
        let old_ids: Vec<crate::incremental::ClauseId> =
            (0..old.clauses.len() as crate::incremental::ClauseId).collect();
        let (_, additions) = clause_delta(&old.clauses, &old_ids, &new.clauses);
        let (_, stats) = classifier
            .updated_typed(
                &new.clauses,
                &additions,
                crate::incremental_ht::HtChangeKind::Addition,
                new_input,
            )
            .unwrap();
        assert!(stats.reused_probes > 0 || stats.resumed_models > 0);
    }

    #[test]
    fn automatic_route_never_selects_uncertified_general_ht() {
        let _test_env = crate::test_env::write();
        // `ht_general` is a measurement arm without a certificate; automatic
        // incremental sessions keep a certified nominal route and still agree
        // with fresh classification after source edits.
        let _environment = lock_environment();
        let before = compact_general_ht_source(false);
        let after = compact_general_ht_source(true);
        let mut session = SourceIncrementalClassifier::new(&before).unwrap();
        assert_ne!(session.route(), "ht_general");
        session.replace_source(&after).unwrap();
        let fresh = SourceIncrementalClassifier::new(&after).unwrap();
        assert_eq!(session.classification(), fresh.classification());
        session.replace_source(&before).unwrap();
        let restored = SourceIncrementalClassifier::new(&before).unwrap();
        assert_eq!(session.classification(), restored.classification());
    }

    #[test]
    fn automatic_card_nominal_route_reuses_typed_probes_and_matches_fresh() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:Shape)) Declaration(Class(:Point)) Declaration(Class(:Other))
 Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:hasPoint)) Declaration(ObjectProperty(:front))
 Declaration(ObjectProperty(:back)) Declaration(NamedIndividual(:a))
 Declaration(NamedIndividual(:b))
 InverseObjectProperties(:front :back)
 ObjectPropertyRange(:back :Other)
 SubClassOf(:Shape ObjectSomeValuesFrom(:front :Other))
 SubClassOf(:Shape ObjectExactCardinality(1 :hasPoint :Point))
 ClassAssertion(:Shape :a)
 ObjectPropertyAssertion(:hasPoint :a :b)
 DifferentIndividuals(:a :b)
 SubClassOf(:X :Y)
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:Shape)) Declaration(Class(:Point)) Declaration(Class(:Other))
 Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:hasPoint)) Declaration(ObjectProperty(:front))
 Declaration(ObjectProperty(:back)) Declaration(NamedIndividual(:a))
 Declaration(NamedIndividual(:b))
 InverseObjectProperties(:front :back)
 ObjectPropertyRange(:back :Other)
 SubClassOf(:Shape ObjectSomeValuesFrom(:front :Other))
 SubClassOf(:Shape ObjectExactCardinality(1 :hasPoint :Point))
 ClassAssertion(:Shape :a)
 ObjectPropertyAssertion(:hasPoint :a :b)
 DifferentIndividuals(:a :b)
 SubClassOf(:X :Y)
 SubClassOf(:Y :Z)
)"#;

        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.route(), "certified_card_nominals");
        assert!(session.retained_backend());

        let receipt = session.replace_source(after).unwrap();
        assert_eq!(receipt.strategy, ChangeStrategy::HtDelta);
        assert!(receipt.meaningful_incremental_update);
        assert!(receipt.retained_states > 0);
        let fresh = SourceIncrementalClassifier::new(after).unwrap();
        assert_eq!(fresh.route(), "certified_card_nominals");
        assert_eq!(session.classification(), fresh.classification());

        let removal = session.replace_source(before).unwrap();
        assert_eq!(removal.strategy, ChangeStrategy::HtDelta);
        assert!(removal.meaningful_incremental_update);
        assert!(removal.retained_states > 0);
        let restored = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.classification(), restored.classification());
    }

    #[test]
    fn automatic_proxy_card_abox_route_reuses_certified_tbox_probes() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:X))
 Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:i)) Declaration(ObjectProperty(:j))
 Declaration(ObjectProperty(:e)) Declaration(ObjectProperty(:k))
 Declaration(ObjectProperty(:p)) Declaration(NamedIndividual(:a))
 Declaration(NamedIndividual(:b))
 InverseObjectProperties(:i :j)
 SubObjectPropertyOf(ObjectPropertyChain(:e :e) :k)
 ObjectPropertyAssertion(:e :a :b)
 ClassAssertion(:A :a) ClassAssertion(:A :b)
 SubClassOf(:A ObjectMinCardinality(2 :p :C))
 SubClassOf(:X :Y)
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:X))
 Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:i)) Declaration(ObjectProperty(:j))
 Declaration(ObjectProperty(:e)) Declaration(ObjectProperty(:k))
 Declaration(ObjectProperty(:p)) Declaration(NamedIndividual(:a))
 Declaration(NamedIndividual(:b))
 InverseObjectProperties(:i :j)
 SubObjectPropertyOf(ObjectPropertyChain(:e :e) :k)
 ObjectPropertyAssertion(:e :a :b)
 ClassAssertion(:A :a) ClassAssertion(:A :b)
 SubClassOf(:A ObjectMinCardinality(2 :p :C))
 SubClassOf(:X :Y) SubClassOf(:Y :Z)
)"#;

        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.route(), "certified_card_proxy_abox");
        assert!(session.retained_backend());

        let addition = session.replace_source(after).unwrap();
        assert_eq!(addition.strategy, ChangeStrategy::HtDelta);
        assert!(addition.meaningful_incremental_update);
        assert!(addition.retained_states > 0);
        let fresh = SourceIncrementalClassifier::new(after).unwrap();
        assert_eq!(session.classification(), fresh.classification());

        let removal = session.replace_source(before).unwrap();
        assert_eq!(removal.strategy, ChangeStrategy::HtDelta);
        assert!(removal.meaningful_incremental_update);
        assert!(removal.retained_states > 0);
        let restored = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.classification(), restored.classification());
    }

    #[test]
    fn automatic_nominal_ni_abox_route_rechecks_and_reuses_models() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
 Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:ri))
 Declaration(ObjectProperty(:p)) Declaration(NamedIndividual(:a))
 Declaration(NamedIndividual(:b))
 InverseObjectProperties(:r :ri)
 FunctionalObjectProperty(:p)
 EquivalentClasses(:A ObjectOneOf(:a))
 ClassAssertion(:A :b) SameIndividual(:a :b)
 SubClassOf(:B ObjectMaxCardinality(1 :p :C))
 SubClassOf(:X :Y)
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
 Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:ri))
 Declaration(ObjectProperty(:p)) Declaration(NamedIndividual(:a))
 Declaration(NamedIndividual(:b))
 InverseObjectProperties(:r :ri)
 FunctionalObjectProperty(:p)
 EquivalentClasses(:A ObjectOneOf(:a))
 ClassAssertion(:A :b) SameIndividual(:a :b)
 SubClassOf(:B ObjectMaxCardinality(1 :p :C))
 SubClassOf(:X :Y) SubClassOf(:Y :Z)
)"#;

        // The typed-ABox SHOIQ specialist is scheduled only by the v1.5.3
        // policy; the general policy does not select it.
        crate::routing::pin_test_policy(crate::routing::RoutingPolicy::V153);
        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.route(), "nominal_ni_abox");
        assert!(session.retained_backend());

        let addition = session.replace_source(after).unwrap();
        assert_eq!(addition.strategy, ChangeStrategy::HtDelta);
        assert!(addition.meaningful_incremental_update);
        assert!(addition.retained_states > 0);
        let fresh = SourceIncrementalClassifier::new(after).unwrap();
        assert_eq!(session.classification(), fresh.classification());

        let removal = session.replace_source(before).unwrap();
        assert_eq!(removal.strategy, ChangeStrategy::HtDelta);
        assert!(removal.meaningful_incremental_update);
        assert!(removal.retained_states > 0);
        let restored = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.classification(), restored.classification());
    }

    #[test]
    fn certified_nominal_route_preserves_singleton_taxonomy_across_rebuilds() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:N))
 Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:r))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 ClassAssertion(:A :a) ObjectPropertyAssertion(:r :a :b)
 EquivalentClasses(:N ObjectOneOf(:a))
 SubClassOf(:X :Y) SubClassOf(:Y :Z) SubClassOf(:Z :X)
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:N))
 Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
 Declaration(ObjectProperty(:r))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 ClassAssertion(:A :a) ObjectPropertyAssertion(:r :a :b)
 EquivalentClasses(:N ObjectOneOf(:a))
 SubClassOf(:X :Y) SubClassOf(:Y :Z) SubClassOf(:Z :X)
 SubClassOf(:X ObjectUnionOf(:Y :Z))
)"#;

        let mut session = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.route(), "certified_nominals");
        assert!(session.retained_backend());
        assert!(session
            .classification()
            .subsumptions
            .contains(&[":N".into(), ":A".into()]));

        let addition = session.replace_source(after).unwrap();
        assert_eq!(addition.strategy, ChangeStrategy::ExactRebuild);
        assert_eq!(addition.retained_states, 0);
        let fresh = SourceIncrementalClassifier::new(after).unwrap();
        assert_eq!(session.classification(), fresh.classification());

        let removal = session.replace_source(before).unwrap();
        assert_eq!(removal.strategy, ChangeStrategy::ExactRebuild);
        assert_eq!(removal.retained_states, 0);
        let restored = SourceIncrementalClassifier::new(before).unwrap();
        assert_eq!(session.classification(), restored.classification());
    }

    #[test]
    fn quasi_order_source_preparation_reuses_disconnected_queries() {
        let _test_env = crate::test_env::write();
        let _environment = lock_environment();
        let before = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
 Declaration(Class(:X)) Declaration(Class(:Y))
 Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
 InverseObjectProperties(:r :s)
 ObjectPropertyRange(:s :B)
 SubClassOf(:A ObjectSomeValuesFrom(:r :C))
)"#;
        let after = r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
 Declaration(Class(:X)) Declaration(Class(:Y))
 Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
 InverseObjectProperties(:r :s)
 ObjectPropertyRange(:s :B)
 SubClassOf(:A ObjectSomeValuesFrom(:r :C))
 SubClassOf(:X :Y)
)"#;
        let _guard = crate::routing::EnvironmentGuard::capture();
        crate::routing::Route::HtQo.apply_environment();
        let old = crate::frontend::ofn_to_clauses(before).unwrap();
        let new = crate::frontend::ofn_to_clauses(after).unwrap();
        let old_input = crate::orchestrate::race::prepare_incremental_qo(&old).unwrap();
        let new_input = crate::orchestrate::race::prepare_incremental_qo(&new).unwrap();
        let classifier =
            crate::incremental_ht::IncrementalQoClassifier::new_typed(&old.clauses, old_input)
                .unwrap();
        let old_ids: Vec<crate::incremental::ClauseId> =
            (0..old.clauses.len() as crate::incremental::ClauseId).collect();
        let (_, additions) = clause_delta(&old.clauses, &old_ids, &new.clauses);
        let (next, stats) = classifier
            .updated_typed(
                &new.clauses,
                &additions,
                crate::incremental_ht::HtChangeKind::Addition,
                new_input,
            )
            .unwrap();
        assert!(stats.reused_queries > 0);
        assert!(next
            .result()
            .subsumptions
            .get("X")
            .is_some_and(|supers| supers.iter().any(|name| name == "Y")));
    }

    /// Kills mutant M9 (`map_incremental_result` dropping internal probe bottom
    /// check): an asserted internal `__km_abox_probe_*` subsumed by `owl:Nothing`
    /// must make the mapped incremental classification inconsistent without
    /// leaking any probe name, and `update_mapped_incremental_result` must
    /// decline row-delta shortcuts on probe ontologies.
    #[test]
    fn map_incremental_result_detects_internal_abox_probe_clash() {
        let _test_env = crate::test_env::write();
        let _lock = lock_environment();
        let mut frontend = super::normalize_selected(
            "Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)))",
            "ht_bridge",
        )
        .unwrap();
        frontend.named = vec!["A".into(), "B".into()];
        frontend.iri_map = [
            ("A".into(), "urn:A".into()),
            ("B".into(), "urn:B".into()),
        ]
        .into_iter()
        .collect();
        frontend.asserted_classes.push("__km_abox_probe_0".into());
        frontend.profile.inert_role_abox_probe_candidate = true;

        let sat = crate::incremental::IncrementalResult {
            subsumptions: [
                ("A".into(), vec!["B".into()]),
                ("B".into(), vec![]),
                ("__km_abox_probe_0".into(), vec!["A".into()]),
            ]
            .into_iter()
            .collect(),
            inconsistent: false,
            dropped: 0,
            unresolved: vec![],
        };
        let mut mapped_sat = map_incremental_result(&frontend, sat.clone());
        assert!(mapped_sat.consistent);
        assert_eq!(
            mapped_sat.subsumptions,
            vec![["urn:A".to_string(), "urn:B".to_string()]]
        );
        assert!(mapped_sat.unsatisfiable.is_empty());

        let unsat = crate::incremental::IncrementalResult {
            subsumptions: [
                ("A".into(), vec!["B".into()]),
                ("B".into(), vec![]),
                (
                    "__km_abox_probe_0".into(),
                    vec!["A".into(), "owl:Nothing".into()],
                ),
            ]
            .into_iter()
            .collect(),
            inconsistent: false,
            dropped: 0,
            unresolved: vec![],
        };
        assert!(!super::update_mapped_incremental_result(
            &frontend,
            &frontend,
            &sat,
            &unsat,
            &mut mapped_sat,
        ));
        let mapped_unsat = map_incremental_result(&frontend, unsat);
        assert!(
            !mapped_unsat.consistent,
            "internal asserted probe subsumed by owl:Nothing must map to inconsistent: {mapped_unsat:?}"
        );
        assert!(mapped_unsat.subsumptions.is_empty());
        assert!(mapped_unsat.unsatisfiable.is_empty());
    }
}

#[cfg(test)]
mod strict_serialized_publication_tests {
    #[test]
    fn strict_serialized_publication_session_refuses_before_read_and_preserves_mode_off() {
        let _lock = crate::test_env::write();
        let _general = crate::test_env::EnvVar::remove("KM_CLASSIFICATION_CHECK");
        let _cover = crate::test_env::EnvVar::remove("KM_FINITE_COVER_CHECK");
        struct Unreadable;
        impl std::io::Read for Unreadable {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> { panic!("read before refusal") }
        }
        impl std::io::BufRead for Unreadable {
            fn fill_buf(&mut self) -> std::io::Result<&[u8]> { panic!("read before refusal") }
            fn consume(&mut self, _: usize) { panic!("read before refusal") }
        }
        for flag in ["KM_CLASSIFICATION_CHECK", "KM_FINITE_COVER_CHECK"] {
            let _enabled = crate::test_env::EnvVar::set(flag, "1");
            let mut output = Vec::new();
            let error = super::run_jsonl_session(Unreadable, &mut output).unwrap_err();
            assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
            assert!(error.to_string().contains("no answer published"));
            assert!(output.is_empty());
        }
        let _general_off = crate::test_env::EnvVar::set("KM_CLASSIFICATION_CHECK", "0");
        let _cover_off = crate::test_env::EnvVar::set("KM_FINITE_COVER_CHECK", "0");
        let mut output = Vec::new();
        let input = b"{\"op\":\"init\",\"functional_syntax\":\"Ontology()\"}\n{\"op\":\"classify\"}\n";
        super::run_jsonl_session(&input[..], &mut output).unwrap();
        let lines = String::from_utf8(output).unwrap();
        let records: Vec<serde_json::Value> = lines.lines()
            .map(|line| serde_json::from_str(line).unwrap()).collect();
        assert_eq!(records.len(), 2);
        assert!(records.iter().all(|record| record["status"] == "ok"));
        assert_eq!(records[1]["op"], "classify");
    }

    #[test]
    fn jsonl_session_does_not_leak_source_data_or_enumerations_removed() {
        let _lock = crate::test_env::write();
        let _general = crate::test_env::EnvVar::remove("KM_CLASSIFICATION_CHECK");
        let _cover = crate::test_env::EnvVar::remove("KM_FINITE_COVER_CHECK");
        let _len = crate::test_env::EnvVar::remove("KM_LENIENT");
        let _unk = crate::test_env::EnvVar::remove("KM_UNKNOWN_DATATYPES");
        let _full = crate::test_env::EnvVar::set("KM_LENIENT_FULL_REPAIR", "1");
        let _removed = crate::test_env::EnvVar::remove("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED");

        let str_ont = "Prefix(:=<http://ex.org/inc#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://ex.org/inc>\n  Declaration(Class(:A))\n  Declaration(DataProperty(:p))\n  Declaration(NamedIndividual(:a))\n  DataPropertyDomain(:p :A)\n  DataPropertyAssertion(:p :a \"hello\"^^xsd:string)\n)\n";
        let date_ont = "Prefix(:=<http://ex.org/inc#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://ex.org/inc>\n  Declaration(Class(:A))\n  Declaration(DataProperty(:p))\n  Declaration(NamedIndividual(:a))\n  Declaration(NamedIndividual(:b))\n  DataPropertyDomain(:p :A)\n  DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date)\n  DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)\n)\n";
        let err_ont = "Prefix(:=<http://ex.org/inc#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://ex.org/inc>\n  Declaration(DataProperty(:p))\n  Declaration(NamedIndividual(:a))\n  DataPropertyAssertion(:p :a \"hello\"^^xsd:string)\n  SubClassOf(:Undeclared :A)\n)\n";

        // Init with lenient xsd:string value_blind must not leave env var set.
        let mut out = Vec::new();
        let line1 = format!(
            "{}\n",
            serde_json::json!({"op":"init","lenient":true,"unknown_datatypes":"free","functional_syntax":str_ont})
        );
        super::run_jsonl_session(line1.as_bytes(), &mut out).unwrap();
        assert!(
            std::env::var_os("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED").is_none(),
            "Init leaked KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED"
        );

        // Replace with lenient xsd:string, shared xsd:date, and erroring lenient
        // revisions must all leave KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED unset.
        let mut out2 = Vec::new();
        let script = format!(
            "{}\n{}\n{}\n{}\n",
            serde_json::json!({"op":"init","lenient":false,"unknown_datatypes":"strict","functional_syntax":"Ontology()"}),
            serde_json::json!({"op":"replace","lenient":true,"unknown_datatypes":"free","functional_syntax":str_ont}),
            serde_json::json!({"op":"replace","lenient":true,"unknown_datatypes":"free","functional_syntax":date_ont}),
            serde_json::json!({"op":"replace","lenient":true,"unknown_datatypes":"free","functional_syntax":err_ont}),
        );
        super::run_jsonl_session(script.as_bytes(), &mut out2).unwrap();
        assert!(
            std::env::var_os("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED").is_none(),
            "Replace leaked KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED"
        );
    }
}
