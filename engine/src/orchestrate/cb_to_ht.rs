//! Convert CB DL-clauses into HT-clauses (the tableau `TInput`). A faithful port
//! of `engine/py/cb_to_ht.py`: the only transform is *reverse Skolemization*
//! (a function symbol `f` from `Body → r(x,f(x))` + `Body → C_i(f(x))` becomes
//! the HT existential `Body → ∃r.fil(x)`), plus RBox edge clauses, the ≥n/≤n
//! slot/eq encodings, nominal fencing, the Horrocks-Sattler transitivity
//! propagation, and the `KM_HT_EMELIM` complementary-definer elimination.
//!
//! Byte-identity with the Python reference depends on two things, both preserved
//! here: concept/role ids are assigned in FIRST-SEEN (insertion) order, and the
//! HT-clauses are emitted in exactly the same pass order.

use std::collections::{HashMap, HashSet};

use crate::json_io::{JAtom, JClause, JRule, JRuleAtom, JRuleTerm, JTerm};

// ---------------------------------------------------------------------------
// KM_HT_RULES (Stage 2): ABox seeding + DL-safe rule firing
// ---------------------------------------------------------------------------
/// The O-guard concept asserted on every named individual node, so a rule
/// variable only ever binds to a named individual (DL-safety): firing a rule on
/// an anonymous ∃-successor is unsound.
const O_GUARD: &str = "__O__";

fn nom_of(ind: &str) -> String {
    format!("__nom__{}", ind)
}

/// A ground ABox fact recognised in the clause set (only when `ht_rules`). The
/// frontend emits assertions as ground clauses (`normalise.rs`): a
/// `ClassAssertion` as `⊤ → q(a)`, a `RoleAssertion` as `⊤ → r(a,b)`,
/// `SameIndividual` as `⊤ → a≈b`, `DifferentIndividuals` as `a≈b → ⊥`.
enum AboxFact {
    Concept(String, String),      // q(a)
    Role(String, String, String), // r(a,b)
    NegativeRole(String, String, String), // ¬r(a,b)
    Same(String, String),         // a ≈ b
    Diff(String, String),         // a ≠ b  (encoded over the proxies, see below)
}

fn ind_name(t: &JTerm) -> Option<&str> {
    if let JTerm::Ind { name } = t {
        Some(name.as_str())
    } else {
        None
    }
}

/// Recognise a ground ABox fact (all terms individuals). Returns `None` for any
/// clause with a variable term — those are TBox/RBox clauses handled normally.
fn abox_fact(c: &JClause) -> Option<AboxFact> {
    if c.body.is_empty() && c.head.len() == 1 {
        return match &c.head[0] {
            JAtom::Concept { concept, term } => Some(AboxFact::Concept(
                concept.clone(),
                ind_name(term)?.to_string(),
            )),
            JAtom::Role {
                role,
                source,
                target,
            } => Some(AboxFact::Role(
                role.clone(),
                ind_name(source)?.to_string(),
                ind_name(target)?.to_string(),
            )),
            JAtom::Eq { left, right } => Some(AboxFact::Same(
                ind_name(left)?.to_string(),
                ind_name(right)?.to_string(),
            )),
        };
    }
    if c.head.is_empty() && c.body.len() == 1 {
        if let JAtom::Role { role, source, target } = &c.body[0] {
            return Some(AboxFact::NegativeRole(role.clone(),
                ind_name(source)?.to_owned(), ind_name(target)?.to_owned()));
        }
        if let JAtom::Eq { left, right } = &c.body[0] {
            return Some(AboxFact::Diff(
                ind_name(left)?.to_string(),
                ind_name(right)?.to_string(),
            ));
        }
    }
    None
}

fn rule_term_name(t: &JRuleTerm) -> (bool, &str) {
    match t {
        JRuleTerm::Var { name } => (false, name.as_str()),
        JRuleTerm::Ind { name } => (true, name.as_str()),
    }
}

fn source_transitive_roles(clauses: &[JClause]) -> HashSet<String> {
    let mut result = HashSet::new();
    for clause in clauses {
        let ([JAtom::Role { role: r, source: JTerm::Var { name: x }, target: JTerm::Var { name: y } },
            JAtom::Role { role: s, source: JTerm::Var { name: yy }, target: JTerm::Var { name: z } }],
            [JAtom::Role { role: t, source: JTerm::Var { name: xx }, target: JTerm::Var { name: zz } }])
            = (clause.body.as_slice(), clause.head.as_slice()) else { continue; };
        let path = |start: &str, middle: &str, end: &str| {
            start == xx && end == zz && start != middle && middle != end && start != end
        };
        // Clause bodies are conjunctions and may be sorted after centering
        // their shared variable. Either atom can be the first path edge.
        if r == s && s == t && ((y == yy && path(x, y, z)) || (z == x && path(yy, z, y))) {
            result.insert(r.clone());
        }
    }
    result
}

/// Exact source consequence, certified by transitive_rule_redundant. Extra
/// body guards remain arbitrary: only the two entailing edges are inspected.
fn rule_redundant_under_transitivity(rule: &JRule, transitive: &HashSet<String>) -> bool {
    !rule.head.is_empty() && rule.head.iter().all(|head| {
        let JRuleAtom::Role { role, source, target } = head else { return false; };
        transitive.contains(role) && rule.body.iter().any(|first| {
            let JRuleAtom::Role { role: r, source: left, target: middle } = first else { return false; };
            r == role && left == source && rule.body.iter().any(|second|
                matches!(second, JRuleAtom::Role { role: s, source: joined, target: right }
                    if s == role && joined == middle && right == target))
        })
    })
}

/// Build the HT clause for one DL-safe rule (`ht_rules` path). Each distinct rule
/// term gets a Subst index; every variable is O-guarded (`__O__(v)`) and every
/// `Ind(a)` term is pinned by `__nom__a(v)`, so the matcher only binds variables
/// to named individuals.
///
/// SameIndividual atoms ARE encoded (the fragment the frontend contract now
/// promises to fire):
///   - a *body* `SameAs(u, v)` guard unifies u and v onto ONE Subst variable
///     (both positions share a node). Sound: a single O-guarded node trivially
///     satisfies u ≈ v, and any binding where the two named individuals are the
///     same collapses onto that node (which then carries both `__nom__` pins).
///   - a *head* `SameAs(u, v)` conclusion emits `HAtom::Eq{u,v}` (the rule
///     derives the equality, which the tableau o-rule then merges).
/// Convert one DL-safe rule (`Body -> H1 ∧ ... ∧ Hk`) into one Horn `HtClause`
/// per head atom (`Body -> Hi`), because an `HtClause.head` is a disjunction
/// whereas a SWRL `Head(...)` is a conjunction.
///
/// A `DifferentIndividuals` atom has NO sound encoding in the fast Ht (it tracks
/// no node distinctness, so a body guard `u ≠ v` cannot be tested and a head
/// `u ≠ v` cannot be recorded). Such a rule is DEFERRED wholesale: `None` is
/// returned and the caller counts it as `dropped`. Dropping a rule from the
/// one-sided consistency precheck is sound (a lost constraint can lose an
/// inconsistency, never invent one). `None` is likewise returned for an empty
/// head. The second tuple element is the individual names the rule references
/// (so they are registered as nominal nodes). Concept/role ids are assigned in
/// `ids`.
fn build_rule_clauses(
    rule: &JRule,
    ids: &mut Ids,
    oguard: usize,
) -> Option<(Vec<HtClause>, Vec<String>)> {
    type Key = (bool, String);
    let key = |t: &JRuleTerm| -> Key {
        let (is_ind, name) = rule_term_name(t);
        (is_ind, name.to_string())
    };
    // Union-find over rule terms; a body `SameAs` unifies its two terms. A body
    // `DifferentIndividuals` defers the whole rule (no sound distinctness here).
    fn find(parent: &mut HashMap<Key, Key>, k: Key) -> Key {
        match parent.get(&k).cloned() {
            Some(p) if p != k => {
                let root = find(parent, p);
                parent.insert(k, root.clone());
                root
            }
            _ => k,
        }
    }
    let mut parent: HashMap<Key, Key> = HashMap::new();
    for a in &rule.body {
        match a {
            JRuleAtom::Same { left, right } => {
                let ra = find(&mut parent, key(left));
                let rb = find(&mut parent, key(right));
                if ra != rb {
                    parent.insert(ra, rb);
                }
            }
            JRuleAtom::Diff { .. } => return None, // no sound distinctness encoding
            _ => {}
        }
    }
    // Resolve every term to its canonical (unified) root up front, so `vget`
    // never mutates the union-find while `conv` holds it.
    let mut canon: HashMap<Key, usize> = HashMap::new();
    let mut next_var = 0usize;
    let mut ind_vars: Vec<(usize, String)> = Vec::new();
    let mut all_vars: Vec<usize> = Vec::new();
    let mut vget = |t: &JRuleTerm| -> usize {
        let root = find(&mut parent, key(t));
        let v = if let Some(&v) = canon.get(&root) {
            v
        } else {
            let v = next_var;
            next_var += 1;
            canon.insert(root, v);
            v
        };
        if !all_vars.contains(&v) {
            all_vars.push(v);
        }
        // pin every `Ind(a)` occurrence, regardless of which side of a SameAs it
        // sits on, so `SameAs(x, a)` still pins x's shared variable to `__nom__a`.
        let (is_ind, name) = rule_term_name(t);
        if is_ind && !ind_vars.iter().any(|(vv, n)| *vv == v && n == name) {
            ind_vars.push((v, name.to_string()));
        }
        v
    };
    let mut conv = |atoms: &[JRuleAtom], ids: &mut Ids, is_head: bool| -> Option<Vec<HAtom>> {
        let mut out = Vec::new();
        for a in atoms {
            match a {
                JRuleAtom::Class { concept, term } => {
                    out.push(HAtom::Concept {
                        neg: false,
                        c: ids.cid(concept),
                        t: vget(term),
                    });
                }
                JRuleAtom::Role {
                    role,
                    source,
                    target,
                } => {
                    let s = vget(source);
                    let t = vget(target);
                    out.push(HAtom::Role {
                        r: ids.rid(role),
                        s,
                        t,
                    });
                }
                JRuleAtom::Same { left, right } => {
                    // Register both terms (variable assignment + `__nom__` pins);
                    // a body guard emits no atom (already unified via `canon`), a
                    // head conclusion emits the equality.
                    let l = vget(left);
                    let r = vget(right);
                    if is_head {
                        out.push(HAtom::Eq { s: l, t: r });
                    }
                }
                JRuleAtom::Diff { .. } => return None, // deferred (see doc comment)
            }
        }
        Some(out)
    };
    let mut body = conv(&rule.body, ids, false)?;
    let head = conv(&rule.head, ids, true)?;
    if head.is_empty() {
        return None;
    }
    for &v in &all_vars {
        body.push(HAtom::Concept {
            neg: false,
            c: oguard,
            t: v,
        });
    }
    let mut inds: Vec<String> = Vec::new();
    for (v, a) in &ind_vars {
        let na = ids.cid(&nom_of(a));
        body.push(HAtom::Concept {
            neg: false,
            c: na,
            t: *v,
        });
        inds.push(a.clone());
    }
    // Rule authors commonly put all class guards before the relational join.
    // The tableau matcher follows body order, so that spelling enumerates the
    // Cartesian product of every class extension before an object-property atom
    // can bind the variables.  Stable role-first ordering is logically inert
    // (a rule body is a conjunction) and lets the usually sparse ABox edges bind
    // both endpoints before the class and O-guard membership checks.
    body.sort_by_key(|atom| {
        if matches!(atom, HAtom::Role { .. }) {
            0
        } else {
            1
        }
    });
    // A SWRL `Head(H1 ... Hk)` is a conjunction while `HtClause.head` is a
    // disjunction; split multi-atom heads into one Horn clause per head atom.
    let clauses = if head.len() == 1 {
        vec![HtClause { body, head }]
    } else {
        head.into_iter()
            .map(|atom| HtClause {
                body: body.clone(),
                head: vec![atom],
            })
            .collect()
    };
    Some((clauses, inds))
}

// ---------------------------------------------------------------------------
// output (TInput) types
// ---------------------------------------------------------------------------
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq, Hash)]
#[serde(tag = "k")]
pub enum HAtom {
    #[serde(rename = "c")]
    Concept { neg: bool, c: usize, t: usize },
    #[serde(rename = "r")]
    Role { r: usize, s: usize, t: usize },
    #[serde(rename = "eq")]
    Eq { s: usize, t: usize },
    #[serde(rename = "e")]
    Exist {
        r: usize,
        neg: bool,
        c: usize,
        t: usize,
    },
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct HtClause {
    pub body: Vec<HAtom>,
    pub head: Vec<HAtom>,
}

/// Executable side of the masked-disjoint-union clause theorem. Every
/// variable mentioned by a clause must lie in one connected component of the
/// undirected body role/equality graph, and the retained TBox may not mention
/// a native-ABox singleton proxy. A true body in a disjoint union then fixes
/// every clause variable to the same summand; concept, role, existential, and
/// equality atoms can all be evaluated in that component.
pub(crate) fn masked_disjoint_union_clause_shape(input: &TInput) -> bool {
    let private: std::collections::HashSet<usize> = input
        .native_abox
        .individuals
        .iter()
        .flat_map(|individual| individual.proxies.iter().copied())
        .collect();

    fn variables(atom: &HAtom) -> [Option<usize>; 2] {
        match atom {
            HAtom::Concept { t, .. } | HAtom::Exist { t, .. } => [Some(*t), None],
            HAtom::Role { s, t, .. } | HAtom::Eq { s, t } => [Some(*s), Some(*t)],
        }
    }

    input.clauses.iter().all(|clause| {
        if clause.body.iter().chain(&clause.head).any(|atom| {
            matches!(atom,
                HAtom::Concept { c, .. } | HAtom::Exist { c, .. }
                    if private.contains(c))
        }) {
            return false;
        }
        let all_variables: std::collections::HashSet<usize> = clause
            .body
            .iter()
            .chain(&clause.head)
            .flat_map(variables)
            .flatten()
            .collect();
        // The theorem-facing contract carries an explicit root. Empty clauses
        // are left to the retained exact route instead of relying on a vacuous
        // source encoding at this boundary.
        let Some(&root) = all_variables.iter().next() else {
            return false;
        };
        let mut adjacency: std::collections::HashMap<usize, Vec<usize>> =
            std::collections::HashMap::new();
        for atom in &clause.body {
            let (left, right) = match atom {
                HAtom::Role { s, t, .. } | HAtom::Eq { s, t } => (*s, *t),
                HAtom::Concept { .. } | HAtom::Exist { .. } => continue,
            };
            adjacency.entry(left).or_default().push(right);
            adjacency.entry(right).or_default().push(left);
        }
        let mut reached = std::collections::HashSet::from([root]);
        let mut pending = vec![root];
        while let Some(current) = pending.pop() {
            if let Some(neighbours) = adjacency.get(&current) {
                for &neighbour in neighbours {
                    if reached.insert(neighbour) {
                        pending.push(neighbour);
                    }
                }
            }
        }
        all_variables.is_subset(&reached)
    })
}

#[cfg(test)]
mod masked_disjoint_union_shape_tests {
    use super::{
        masked_disjoint_union_clause_shape, HAtom, HtClause, NativeIndividualJson, TInput,
    };

    #[test]
    fn accepts_connected_role_chain_clause() {
        let _test_env = crate::test_env::write();
        let mut input = TInput::default();
        input.clauses.push(HtClause {
            body: vec![
                HAtom::Role { r: 0, s: 0, t: 1 },
                HAtom::Role { r: 1, s: 1, t: 2 },
            ],
            head: vec![HAtom::Role { r: 2, s: 0, t: 2 }],
        });
        assert!(masked_disjoint_union_clause_shape(&input));
    }

    #[test]
    fn rejects_a_disconnected_head_variable() {
        let _test_env = crate::test_env::write();
        let mut input = TInput::default();
        input.clauses.push(HtClause {
            body: vec![HAtom::Concept {
                neg: false,
                c: 0,
                t: 0,
            }],
            head: vec![HAtom::Concept {
                neg: false,
                c: 1,
                t: 1,
            }],
        });
        assert!(!masked_disjoint_union_clause_shape(&input));
    }

    #[test]
    fn body_equality_connects_components() {
        let _test_env = crate::test_env::write();
        let mut input = TInput::default();
        input.clauses.push(HtClause {
            body: vec![HAtom::Eq { s: 0, t: 1 }],
            head: vec![HAtom::Concept {
                neg: false,
                c: 0,
                t: 1,
            }],
        });
        assert!(masked_disjoint_union_clause_shape(&input));
    }

    #[test]
    fn rejects_a_private_proxy_in_the_tbox() {
        let _test_env = crate::test_env::write();
        let mut input = TInput::default();
        input.native_abox.individuals.push(NativeIndividualJson {
            proxies: vec![7],
            assertions: vec![],
            rule_non_bindable: false,
        });
        input.clauses.push(HtClause {
            body: vec![],
            head: vec![HAtom::Concept {
                neg: false,
                c: 7,
                t: 0,
            }],
        });
        assert!(!masked_disjoint_union_clause_shape(&input));
    }

    #[test]
    fn rejects_a_variable_free_clause() {
        let _test_env = crate::test_env::write();
        let mut input = TInput::default();
        input.clauses.push(HtClause {
            body: vec![],
            head: vec![],
        });
        assert!(!masked_disjoint_union_clause_shape(&input));
    }
}

/// Source-side atoms for the Lean-checked direct DL-clause projection.  This
/// intentionally has no constructors for functions, individuals, auxiliaries,
/// or bottom-head erasure: those transformations need their own proof objects.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum DirectProjectionAtom {
    Con {
        concept: String,
        node: String,
        neg: bool,
    },
    Rol {
        role: String,
        source: String,
        target: String,
    },
    Ex {
        role: String,
        filler: String,
        node: String,
        neg: bool,
    },
    Equal {
        left: String,
        right: String,
    },
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct DirectProjectionClause {
    #[serde(rename = "variableNames")]
    pub variable_names: Vec<String>,
    pub body: Vec<DirectProjectionAtom>,
    pub head: Vec<DirectProjectionAtom>,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct SkolemProjectionPair {
    #[serde(rename = "variableNames")]
    pub variable_names: Vec<String>,
    pub body: Vec<DirectProjectionAtom>,
    pub source: String,
    pub function: String,
    pub role: String,
    pub filler: String,
    pub neg: bool,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct MixedProjectionSource {
    pub functions: Vec<String>,
    pub direct: Vec<DirectProjectionClause>,
    pub pairs: Vec<SkolemProjectionPair>,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct BundleProjectionLit {
    pub concept: String,
    pub neg: bool,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct SkolemProjectionBundle {
    #[serde(rename = "variableNames")]
    pub variable_names: Vec<String>,
    pub body: Vec<DirectProjectionAtom>,
    pub source: String,
    pub function: String,
    pub role: String,
    pub fillers: Vec<BundleProjectionLit>,
    pub definer: String,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct BundleProjectionDomainExtra {
    pub bundle: usize,
    pub path: Vec<String>,
    pub domain: BundleProjectionLit,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct BundleProjectionSource {
    pub source_concepts: Vec<String>,
    pub functions: Vec<String>,
    pub direct: Vec<DirectProjectionClause>,
    pub bundles: Vec<SkolemProjectionBundle>,
    pub domain_extras: Vec<BundleProjectionDomainExtra>,
}

#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub struct Fenced {
    pub reason: String,
    pub detail: String,
}

/// KM_HT_CARD: a first-class number restriction in the TInput, resolved to HT
/// concept/role ids. `min` ⇒ `≥n role.filler`, else `≤n role.filler`. The HT
/// worker (`run_json`) installs these via `set_card_defs_raw`; the clausal
/// `⋁ Eq` pigeonhole for each marker is dropped from `clauses`.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CardDefJson {
    pub marker: usize,
    pub min: bool,
    pub n: u32,
    pub role: usize,
    pub filler: usize,
    #[serde(default)]
    pub exact: bool,
}

/// Definition indices whose exact semantics come from one removed,
/// structurally complementary frontend recognition split. Lean independently
/// checks the referenced definitions, pair disjointness, and `exact` flags.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CardinalityExactPairJson {
    pub maximum: usize,
    pub minimum: usize,
}

fn expected_minimum_role_clause(definition: &crate::json_io::CardMeta, index: u32) -> JClause {
    let x = JTerm::Var { name: "x".into() };
    let target = JTerm::Fun {
        function: format!("f_{}_{}", definition.marker, index),
        arg: Box::new(x.clone()),
    };
    JClause {
        body: vec![JAtom::Concept {
            concept: definition.marker.clone(),
            term: x.clone(),
        }],
        head: vec![JAtom::Role {
            role: definition.role.clone(),
            source: x,
            target,
        }],
    }
}

fn expected_minimum_filler_clause(definition: &crate::json_io::CardMeta, index: u32) -> JClause {
    let x = JTerm::Var { name: "x".into() };
    JClause {
        body: vec![JAtom::Concept {
            concept: definition.marker.clone(),
            term: x.clone(),
        }],
        head: vec![JAtom::Concept {
            concept: definition.filler.clone(),
            term: JTerm::Fun {
                function: format!("f_{}_{}", definition.marker, index),
                arg: Box::new(x),
            },
        }],
    }
}

fn expected_minimum_distinct_clause(
    definition: &crate::json_io::CardMeta,
    left: u32,
    right: u32,
) -> JClause {
    let x = JTerm::Var { name: "x".into() };
    let function = |index| JTerm::Fun {
        function: format!("f_{}_{}", definition.marker, index),
        arg: Box::new(x.clone()),
    };
    JClause {
        body: vec![
            JAtom::Concept {
                concept: definition.marker.clone(),
                term: x.clone(),
            },
            JAtom::Eq {
                left: function(left),
                right: function(right),
            },
        ],
        head: Vec::new(),
    }
}

fn expected_maximum_clause(definition: &crate::json_io::CardMeta) -> Option<JClause> {
    let bound = usize::try_from(definition.n).ok()?;
    let witness_count = bound.checked_add(1)?;
    let x = JTerm::Var { name: "x".into() };
    let mut body = vec![JAtom::Concept {
        concept: definition.marker.clone(),
        term: x.clone(),
    }];
    for index in 0..witness_count {
        let witness = JTerm::Var {
            name: format!("y{index}"),
        };
        body.push(JAtom::Role {
            role: definition.role.clone(),
            source: x.clone(),
            target: witness.clone(),
        });
        body.push(JAtom::Concept {
            concept: definition.filler.clone(),
            term: witness,
        });
    }
    let mut head = Vec::new();
    for left in 0..witness_count {
        for right in (left + 1)..witness_count {
            head.push(JAtom::Eq {
                left: JTerm::Var {
                    name: format!("y{left}"),
                },
                right: JTerm::Var {
                    name: format!("y{right}"),
                },
            });
        }
    }
    Some(JClause { body, head })
}

fn cardinality_expansion_complete(
    clauses: &[JClause],
    definitions: &[crate::json_io::CardMeta],
) -> bool {
    definitions.iter().all(|definition| {
        if definition.min {
            (0..definition.n).all(|index| {
                clauses.contains(&expected_minimum_role_clause(definition, index))
                    && clauses.contains(&expected_minimum_filler_clause(definition, index))
            }) && (0..definition.n).all(|left| {
                ((left + 1)..definition.n).all(|right| {
                    clauses.contains(&expected_minimum_distinct_clause(definition, left, right))
                })
            })
        } else {
            expected_maximum_clause(definition).is_some_and(|clause| clauses.contains(&clause))
        }
    })
}

/// Numeric, independently validated named-individual state consumed by the
/// fast hypertableau.  Indices in `different`/role assertions refer to
/// `individuals`; concept and role values use this TInput's id tables.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, Default, PartialEq, Eq)]
#[serde(default)]
pub struct NativeAboxJson {
    pub complete: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub individuals: Vec<NativeIndividualJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub different: Vec<(usize, usize)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub role_assertions: Vec<(usize, usize, usize)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub negative_role_assertions: Vec<(usize, usize, usize)>,
    /// DL-safe rules to execute lazily inside the native Konclude HT bridge.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub rules: Vec<NativeRuleJson>,
}

impl NativeAboxJson {
    pub fn is_empty(&self) -> bool {
        !self.complete
            && self.individuals.is_empty()
            && self.different.is_empty()
            && self.role_assertions.is_empty()
            && self.negative_role_assertions.is_empty()
            && self.rules.is_empty()
    }
}

#[derive(serde::Serialize, serde::Deserialize, Copy, Clone, Debug, PartialEq, Eq)]
pub enum NativeRuleTermJson {
    Var(usize),
    Ind(usize),
}

#[derive(serde::Serialize, serde::Deserialize, Copy, Clone, Debug, PartialEq, Eq)]
pub enum NativeRuleAtomJson {
    Class {
        concept: usize,
        term: NativeRuleTermJson,
    },
    Role {
        role: usize,
        source: NativeRuleTermJson,
        target: NativeRuleTermJson,
    },
    Same {
        left: NativeRuleTermJson,
        right: NativeRuleTermJson,
    },
    Diff {
        left: NativeRuleTermJson,
        right: NativeRuleTermJson,
    },
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeRuleJson {
    pub num_vars: usize,
    pub body: Vec<NativeRuleAtomJson>,
    pub head: Vec<NativeRuleAtomJson>,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, Default, PartialEq, Eq)]
#[serde(default)]
pub struct NativeIndividualJson {
    /// Every proxy denotes this same singleton and is seeded on one root.
    pub proxies: Vec<usize>,
    /// Positive normalized concept markers for source ClassAssertions.
    pub assertions: Vec<usize>,
    /// True iff this individual is excluded from DL-safe rule variable
    /// binding (e.g. an anonymous individual outside `N_I(O)`).
    #[serde(default, skip_serializing_if = "is_false")]
    pub rule_non_bindable: bool,
}

#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
#[serde(default)]
pub struct TInput {
    /// Source-derived role sorts for finite rule-model verification only.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule_data_roles: Option<Vec<bool>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule_source_classes: Option<crate::frontend::profile::RuleSourceClasses>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule_source_abox: Option<crate::frontend::profile::RuleSourceAbox>,
    pub concepts: Vec<String>,
    pub roles: Vec<String>,
    pub clauses: Vec<HtClause>,
    /// Complete source list for the Lean direct-projection checker. `None`
    /// means that at least one converter transformation still lacks a proved
    /// projection constructor, so certified HT publication must defer.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub direct_projection_source: Option<Vec<DirectProjectionClause>>,
    /// Complete mixed direct/Skolem source evidence. This is present only when
    /// every input clause belongs to a proved projection constructor.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mixed_projection_source: Option<MixedProjectionSource>,
    /// Complete direct/multi-filler Skolem-bundle source evidence. Lean still
    /// checks the reconstructed target exactly, so any unproved converter extra
    /// causes certified publication to defer.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bundle_projection_source: Option<BundleProjectionSource>,
    pub queries: Vec<usize>,
    pub dropped: usize,
    pub fenced: Vec<Fenced>,
    pub inverse: bool,
    pub number: bool,
    /// A normalized-RBox recheck that every first-class number role is in a
    /// component disjoint from inverse/symmetric and non-simple roles. This
    /// does not remove inverse semantics: their two swapped role clauses stay
    /// in `clauses`. It only proves that the missing SHOIQ NN/NI rule has no
    /// number-role premise for this input.
    #[serde(default, skip_serializing_if = "is_false")]
    pub inverse_cardinality_role_separable: bool,
    pub nominals: Vec<usize>,
    /// Auditable source payload retained for the native Konclude bridge.
    #[serde(
        default,
        skip_serializing_if = "crate::json_io::NominalAboxMeta::is_empty"
    )]
    pub nominal_abox: crate::json_io::NominalAboxMeta,
    /// Numeric exact payload for the fast Ht.  Produced only after independent
    /// name/id/coverage validation of `nominal_abox`.
    #[serde(default, skip_serializing_if = "NativeAboxJson::is_empty")]
    pub native_abox: NativeAboxJson,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub card_defs: Vec<CardDefJson>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub cardinality_exact_pairs: Vec<CardinalityExactPairJson>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub cardinality_projection_complete: bool,
    /// Detected role chains `(R1, R2, R)` for `R1∘R2⊑R` (KM_KEEP_CHAIN_AXIOMS).
    /// Populated from the raw chain axioms, which are EXCLUDED from `clauses`
    /// (they bloat cb_to_ht's cardinality/disjunction expansion).  Consumed by
    /// the Ht chain-unfolding (`ht_chain_unfolding_clauses`) and the QoSat
    /// fprop chain-unfolding for the faithful Konclude role-automaton port.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub chains: Vec<(usize, usize, usize)>,
    /// Transitive roles (KM_KEEP_CHAIN_AXIOMS), from the raw `R∘R⊑R` axioms.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub transitive: Vec<usize>,
    /// Source RBox object-property domains `(role, concept)`. The DL-clause
    /// copies alone cannot distinguish these axioms from clausifier-generated
    /// guarded class rules. The Konclude bridge uses this provenance to fill
    /// `CRole::domainLinker` exactly.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub role_domains: Vec<(usize, usize)>,
    /// Source RBox object-property ranges `(role, concept)`, paired with
    /// [`TInput::role_domains`] for exact native `CRole` construction.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub role_ranges: Vec<(usize, usize)>,
    /// Fresh-concept structural definitions retained by the frontend. The
    /// bridge resolves these markers to native signed SOME/ALL/AND/OR concepts
    /// when triggered absorption is enabled.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub definers: Vec<crate::json_io::DefinerMeta>,
    /// Normalized source TBox. The bridge absorbs this before clausification,
    /// matching Konclude's preprocessing boundary.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub source_axioms: Vec<crate::json_io::SourceAxiomMeta>,
    /// True iff `source_axioms` captured the complete normalized TBox partition
    /// from a `KM_TRIGGER_ABSORB=1` frontend pass, even when `source_axioms` is
    /// legitimately empty (zero TBox axioms).
    #[serde(default, skip_serializing_if = "is_false")]
    pub source_axioms_complete: bool,
    /// Source data properties (role ids), present only when the source also
    /// has individuals or nominals (`FrontendResult::data_roles`). Data
    /// successors share the completion graph with objects, so a role listed
    /// here sends the native bridge through its datatype admission gate even
    /// when no `__dt__` concept occurs (docs/NOMINALS-CB.md, m2197).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub data_roles: Vec<usize>,
    /// Anytime mode only (`orchestrate::anytime`): the registered fingerprint
    /// of the worker input this TInput was converted from. Set explicitly by
    /// the conversion sites that opt in; the tableau classifier writes
    /// snapshots only when it is set, and the supervisor uses them only when
    /// that input is part of the ontology's clause set. Never set otherwise,
    /// so the wire form is unchanged.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub anytime_input: Option<String>,
    /// Anytime mode only: the conversion carries the whole worker input (no
    /// ABox, nothing dropped or fenced, no proxy), so a model of this input
    /// is a model of the ontology.
    #[serde(default, skip_serializing_if = "is_false")]
    pub anytime_faithful: bool,
}

/// Record the frontend's source data properties on a converted input. Names
/// the conversion did not register (unused properties) are skipped.
pub fn attach_data_roles(tin: &mut TInput, names: &[String]) {
    if names.is_empty() {
        return;
    }
    let wanted: std::collections::HashSet<&str> = names.iter().map(String::as_str).collect();
    tin.data_roles = tin
        .roles
        .iter()
        .enumerate()
        .filter_map(|(id, name)| wanted.contains(name.as_str()).then_some(id))
        .collect();
}

fn is_false(value: &bool) -> bool {
    !*value
}

/// Resolve and validate the frontend's typed ABox against a converted TInput.
/// The function is intentionally fail closed: it installs no partial native
/// state, and a nominal-bearing incomplete payload adds a route fence.
pub fn install_nominal_abox(tin: &mut TInput, meta: &crate::json_io::NominalAboxMeta) -> bool {
    install_nominal_abox_with_same(tin, meta, false)
}

/// Maximum number of distinct variables admitted in a single native DL-safe rule.
pub(crate) const NATIVE_RULE_MAX_VARS: usize = 16;

/// Validate and normalize a frontend `NominalAboxMeta` for native DL-safe rule
/// execution inside `konclude_ht`. Succeeds ONLY when:
/// 1. Every entry in `meta.unsupported` is the exact DL-safe rule contract marker
///    (no other ABox omission or mismatch exists).
/// 2. `meta.rule_domain_individuals` is non-empty (exact certified `N_I(O)`).
///
/// Any named individual in `rule_domain_individuals` that carries no explicit
/// ABox assertion receives a proxy-backed `NominalIndividualMeta` entry so
/// DL-safe rule variables quantify over the exact domain `N_I(O)`.
pub(crate) fn nominal_abox_for_native_rules(
    meta: &crate::json_io::NominalAboxMeta,
) -> Option<crate::json_io::NominalAboxMeta> {
    use std::collections::HashSet;

    if meta.rule_domain_individuals.is_empty() {
        return None;
    }
    if meta
        .unsupported
        .iter()
        .any(|reason| !reason.ends_with(crate::frontend::RULES_ABOX_UNSUPPORTED_SUFFIX))
    {
        return None;
    }
    let mut out = meta.clone();
    out.unsupported.clear();
    out.complete = true;
    let mut existing: HashSet<String> = out
        .individuals
        .iter()
        .map(|entry| entry.individual.clone())
        .collect();
    let mut used_proxies: HashSet<String> = out
        .individuals
        .iter()
        .flat_map(|entry| entry.proxies.iter().cloned())
        .collect();
    for ind in &meta.rule_domain_individuals {
        if existing.insert(ind.clone()) {
            let proxy = format!("__nom__{ind}");
            if !used_proxies.insert(proxy.clone()) {
                return None;
            }
            out.individuals.push(crate::json_io::NominalIndividualMeta {
                individual: ind.clone(),
                proxies: vec![proxy],
                assertions: Vec::new(),
                assertion_markers: Vec::new(),
            });
        }
    }
    out.individuals
        .sort_unstable_by(|a, b| a.individual.cmp(&b.individual));
    Some(out)
}

/// Compute the full upward RBox closure of non-simple roles and the connected
/// components of proper role chains over `tin`.
///
/// A role `R` is non-simple if `R` is transitive, `R` is the head of a role
/// chain `S o T <= R` (either in `tin.chains` or as a multi-role clause in
/// `tin.clauses`), or `R` has a non-simple sub-role (including through inverses
/// and symmetry, since `S` is non-simple iff `S^-` is non-simple).
pub(crate) fn compute_non_simple_roles(
    tin: &TInput,
) -> (std::collections::HashSet<usize>, std::collections::HashSet<usize>) {
    use std::collections::HashSet;

    let n_roles = tin.roles.len();
    let mut non_simple: HashSet<usize> = tin.transitive.iter().copied().collect();
    let mut proper_chain_roles: HashSet<usize> = HashSet::new();
    let mut super_edges: Vec<(usize, usize)> = Vec::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_roles];

    for &(left, right, target) in &tin.chains {
        non_simple.insert(target);
        if left < n_roles && right < n_roles && target < n_roles {
            for &(a, b) in &[(left, right), (left, target), (right, target)] {
                adj[a].push(b);
                adj[b].push(a);
            }
        }
        if !(left == right && right == target && tin.transitive.contains(&left)) {
            proper_chain_roles.extend([left, right, target]);
        }
    }

    for clause in &tin.clauses {
        let body_roles: Vec<usize> = clause
            .body
            .iter()
            .filter_map(|atom| match atom {
                HAtom::Role { r, .. } => Some(*r),
                _ => None,
            })
            .collect();
        let head_roles: Vec<usize> = clause
            .head
            .iter()
            .filter_map(|atom| match atom {
                HAtom::Role { r, .. } => Some(*r),
                _ => None,
            })
            .collect();
        if body_roles.len() == 1 && !head_roles.is_empty() {
            let sub = body_roles[0];
            for &sup in &head_roles {
                if sub != sup {
                    super_edges.push((sub, sup));
                    if sub < n_roles && sup < n_roles {
                        adj[sub].push(sup);
                        adj[sup].push(sub);
                    }
                }
            }
        } else if body_roles.len() >= 2 && !head_roles.is_empty() {
            for &sup in &head_roles {
                non_simple.insert(sup);
                proper_chain_roles.insert(sup);
            }
            for &sub in &body_roles {
                proper_chain_roles.insert(sub);
            }
            for &a in body_roles.iter().chain(head_roles.iter()) {
                for &b in body_roles.iter().chain(head_roles.iter()) {
                    if a != b && a < n_roles && b < n_roles {
                        adj[a].push(b);
                    }
                }
            }
        }
    }

    loop {
        let before = non_simple.len();
        for &(sub, sup) in &super_edges {
            if non_simple.contains(&sub) {
                non_simple.insert(sup);
            }
        }
        if non_simple.len() == before {
            break;
        }
    }

    // Expand proper_chain_roles across role-clause components (matches
    // `native_abox_role_automata_separable` in `race.rs`).
    let mut stack: Vec<usize> = proper_chain_roles.iter().copied().collect();
    while let Some(r) = stack.pop() {
        if r >= n_roles {
            continue;
        }
        for &next in &adj[r] {
            if proper_chain_roles.insert(next) {
                stack.push(next);
            }
        }
    }

    (non_simple, proper_chain_roles)
}

/// Install the typed ABox, optionally collapsing source `SameIndividual`
/// components into one native root.
///
/// Equality collapsing is deliberately not part of the generic bridge
/// contract: on large equality-heavy ABoxes it can divert classification away
/// from the exact CB fallback. The certified nominal-NI specialist opts in
/// explicitly after its source-profile gate has selected that route.
pub(crate) fn install_nominal_abox_with_same(
    tin: &mut TInput,
    meta: &crate::json_io::NominalAboxMeta,
    allow_same: bool,
) -> bool {
    install_nominal_abox_with_rules(tin, meta, &[], &[], allow_same, false)
}

/// Install the typed ABox and (when `allow_rules` is true) compile admissible
/// DL-safe rules into `tin.native_abox.rules` for lazy/semi-naive execution
/// inside `konclude_ht`. Fails closed on any unsupported rule atom, unresolved
/// constant, non-simple body role, or incomplete ABox certificate.
pub(crate) fn install_nominal_abox_with_rules(
    tin: &mut TInput,
    meta: &crate::json_io::NominalAboxMeta,
    rules: &[JRule],
    data_roles: &[String],
    allow_same: bool,
    allow_rules: bool,
) -> bool {
    use std::collections::{HashMap, HashSet};

    let source_meta = meta;
    let normalized_rule_meta = if allow_rules && !rules.is_empty() {
        let Some(norm) = nominal_abox_for_native_rules(meta) else {
            tin.nominal_abox = source_meta.clone();
            if std::env::var_os("KM_TIMING").is_some() {
                eprintln!(
                    "native ABox+rules conversion declined: {}",
                    if meta.unsupported.is_empty() {
                        "missing certified rule domain individuals".to_string()
                    } else {
                        meta.unsupported.join("; ")
                    }
                );
            }
            return false;
        };
        Some(norm)
    } else {
        None
    };
    let effective_source_meta = normalized_rule_meta.as_ref().unwrap_or(meta);

    // Pre-merge (docs/HYBRID-CB-HT.md section 13): with equality admitted,
    // install the quotient of the ABox by its `SameIndividual` classes and
    // rename the source TBox's nominals to the representatives. Every
    // consumer of the typed ABox then sees an equality-free ABox whose models
    // are the original models up to the renaming. `KM_NO_SAME_PREMERGE=1`
    // keeps the previous encoding (`{b}(a)` assertions merged at run time).
    // Rule inputs carry a second, unrenamed source ABox and keep that path.
    let quotient = if allow_same
        && !effective_source_meta.same.is_empty()
        && tin.rule_source_abox.is_none()
        && std::env::var_os("KM_NO_SAME_PREMERGE").is_none()
    {
        quotient_same_individuals(effective_source_meta)
    } else {
        None
    };
    let (meta, renamed_axioms, quotient_rename) = match &quotient {
        Some((quotient, rename)) => {
            if std::env::var_os("KM_TIMING").is_some() {
                eprintln!(
                    "native ABox pre-merge: {} SameIndividual pair(s), {} individual(s) to {} class(es)",
                    effective_source_meta.same.len(),
                    effective_source_meta.individuals.len(),
                    quotient.individuals.len(),
                );
            }
            let axioms: Vec<crate::json_io::SourceAxiomMeta> = tin
                .source_axioms
                .iter()
                .map(|axiom| crate::json_io::SourceAxiomMeta {
                    kind: axiom.kind,
                    left: rename_concept_individuals(&axiom.left, rename),
                    right: rename_concept_individuals(&axiom.right, rename),
                })
                .collect();
            (quotient, Some(axioms), Some(rename))
        }
        None => (effective_source_meta, None, None),
    };
    tin.nominal_abox = meta.clone();
    let has_nominal_input = !meta.individuals.is_empty()
        || !meta.same.is_empty()
        || !meta.different.is_empty()
        || !meta.role_assertions.is_empty()
        || !meta.negative_role_assertions.is_empty()
        || !tin.nominals.is_empty();
    // An absent ABox needs no coverage certificate. Older payloads and serde's
    // default represent that identity case as `complete=false` with every ABox
    // collection empty. Rejecting it suppresses an otherwise faithful
    // HT/bridge racer and diverts large TBoxes to a slower, higher-memory
    // CB-only execution even though there is nothing to install.
    if !has_nominal_input {
        return true;
    }

    // Resolve against scratch vectors.  Nothing semantic is installed until
    // every name, index, and coverage invariant has passed.
    let resolved = (|| -> Result<
        (
            NativeAboxJson,
            Vec<String>,
            Vec<String>,
            Vec<HtClause>,
            Vec<usize>,
        ),
        String,
    > {
        if !meta.complete || !meta.unsupported.is_empty() {
            return Err(if meta.unsupported.is_empty() {
                "frontend ABox coverage certificate is false".into()
            } else {
                meta.unsupported.join("; ")
            });
        }
        if !allow_same && !meta.same.is_empty() {
            return Err(
                "SameIndividual requires equality merging not implemented by the native HT bridge"
                    .into(),
            );
        }
        let mut concepts = tin.concepts.clone();
        let mut roles = tin.roles.clone();
        let mut concept_ids: HashMap<String, usize> = concepts
            .iter()
            .cloned()
            .enumerate()
            .map(|(id, name)| (name, id))
            .collect();
        let mut role_ids: HashMap<String, usize> = roles
            .iter()
            .cloned()
            .enumerate()
            .map(|(id, name)| (name, id))
            .collect();
        let mut individual_ids = HashMap::new();
        let mut proxy_owner = HashMap::new();
        let mut native = NativeAboxJson::default();

        let mut entry_ids = HashMap::new();
        for (index, entry) in meta.individuals.iter().enumerate() {
            if entry_ids.insert(entry.individual.as_str(), index).is_some() {
                return Err(format!("duplicate individual {}", entry.individual));
            }
        }
        let mut parent: Vec<usize> = (0..meta.individuals.len()).collect();
        fn find(parent: &mut [usize], mut item: usize) -> usize {
            while parent[item] != item {
                parent[item] = parent[parent[item]];
                item = parent[item];
            }
            item
        }
        for (left, right) in &meta.same {
            let left = *entry_ids
                .get(left.as_str())
                .ok_or_else(|| format!("SameIndividual left {left} is unresolved"))?;
            let right = *entry_ids
                .get(right.as_str())
                .ok_or_else(|| format!("SameIndividual right {right} is unresolved"))?;
            let left_root = find(&mut parent, left);
            let right_root = find(&mut parent, right);
            if left_root != right_root {
                parent[right_root] = left_root;
            }
        }
        let mut groups: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for index in 0..meta.individuals.len() {
            let root = find(&mut parent, index);
            groups.entry(root).or_default().push(index);
        }

        let rule_domain_set: HashSet<&str> = if allow_rules && !rules.is_empty() {
            source_meta
                .rule_domain_individuals
                .iter()
                .map(|name| {
                    quotient_rename
                        .and_then(|ren| ren.get(name))
                        .map(String::as_str)
                        .unwrap_or(name.as_str())
                })
                .collect()
        } else {
            HashSet::new()
        };

        for members in groups.values() {
            let native_index = native.individuals.len();
            let mut proxies = Vec::new();
            let mut assertions = Vec::new();
            let mut has_bindable_member = false;
            for &entry_index in members {
                let entry = &meta.individuals[entry_index];
                if !rule_domain_set.is_empty()
                    && rule_domain_set.contains(entry.individual.as_str())
                {
                    has_bindable_member = true;
                }
                individual_ids.insert(entry.individual.as_str(), native_index);
                if entry.proxies.is_empty() {
                    return Err(format!("individual {} has no proxy", entry.individual));
                }
                if entry.assertions.len() != entry.assertion_markers.len() {
                    return Err(format!(
                        "individual {} has {} assertion(s) but {} marker(s)",
                        entry.individual,
                        entry.assertions.len(),
                        entry.assertion_markers.len()
                    ));
                }
                for proxy in &entry.proxies {
                    if proxy.is_empty() {
                        return Err(format!("individual {} has an empty proxy", entry.individual));
                    }
                    if proxy_owner
                        .insert(proxy.as_str(), native_index)
                        .is_some_and(|owner| owner != native_index)
                    {
                        return Err(format!("proxy {proxy} belongs to multiple individuals"));
                    }
                    let id = match concept_ids.get(proxy) {
                        Some(&id) => id,
                        None => {
                            let id = concepts.len();
                            concepts.push(proxy.clone());
                            concept_ids.insert(proxy.clone(), id);
                            id
                        }
                    };
                    proxies.push(id);
                }
                for marker in &entry.assertion_markers {
                    let id = match concept_ids.get(marker) {
                        Some(&id) => id,
                        // A named class that occurs only in an ABox assertion
                        // has no TBox clause occurrence, so conversion has not
                        // allocated it yet. The typed frontend payload is the
                        // authoritative occurrence and can allocate that name
                        // exactly. Generated markers still require their
                        // defining clauses and therefore fail closed.
                        None if !is_internal(marker) => {
                            let id = concepts.len();
                            concepts.push(marker.clone());
                            concept_ids.insert(marker.clone(), id);
                            id
                        }
                        None => {
                            return Err(format!(
                                "ClassAssertion marker {marker} for {} is unresolved",
                                entry.individual
                            ));
                        }
                    };
                    assertions.push(id);
                }
            }
            proxies.sort_unstable();
            proxies.dedup();
            assertions.sort_unstable();
            assertions.dedup();
            let rule_non_bindable =
                allow_rules && !rules.is_empty() && !has_bindable_member;
            native.individuals.push(NativeIndividualJson {
                proxies,
                assertions,
                rule_non_bindable,
            });
        }

        for (left, right) in &meta.different {
            let pair = (
                *individual_ids
                    .get(left.as_str())
                    .ok_or_else(|| format!("DifferentIndividuals left {left} is unresolved"))?,
                *individual_ids
                    .get(right.as_str())
                    .ok_or_else(|| format!("DifferentIndividuals right {right} is unresolved"))?,
            );
            native.different.push(pair);
        }

        fn resolve_roles(
            assertions: &[crate::json_io::NominalRoleAssertionMeta],
            individual_ids: &HashMap<&str, usize>,
            role_ids: &mut HashMap<String, usize>,
            roles: &mut Vec<String>,
        ) -> Result<Vec<(usize, usize, usize)>, String> {
            let mut out = Vec::with_capacity(assertions.len());
            for assertion in assertions {
                if is_universal_object_role(&assertion.role) {
                    return Err(format!(
                        "builtin object role {} is outside native ABox",
                        assertion.role
                    ));
                }
                let source = *individual_ids.get(assertion.source.as_str()).ok_or_else(|| {
                    format!("role assertion source {} is unresolved", assertion.source)
                })?;
                let target = *individual_ids.get(assertion.target.as_str()).ok_or_else(|| {
                    format!("role assertion target {} is unresolved", assertion.target)
                })?;
                let role = match role_ids.get(&assertion.role) {
                    Some(&role) => role,
                    None => {
                        // A role occurring only negatively has no clause
                        // occurrence.  The typed source name authorizes this
                        // otherwise empty role id.
                        let role = roles.len();
                        roles.push(assertion.role.clone());
                        role_ids.insert(assertion.role.clone(), role);
                        role
                    }
                };
                out.push((role, source, target));
            }
            Ok(out)
        }
        native.role_assertions = resolve_roles(
            &meta.role_assertions,
            &individual_ids,
            &mut role_ids,
            &mut roles,
        )?;
        native.negative_role_assertions = resolve_roles(
            &meta.negative_role_assertions,
            &individual_ids,
            &mut role_ids,
            &mut roles,
        )?;

        // A negative ground role assertion is exactly the guarded clash clause
        // {a}(x) ∧ R(x,y) ∧ {b}(y) -> ⊥.  Ordinary subrole/inverse/chain edge
        // propagation therefore makes the constraint apply to derived edges too.
        let mut negative_clauses = Vec::new();
        for &(role, source, target) in &native.negative_role_assertions {
            let source_proxy = *native.individuals[source]
                .proxies
                .first()
                .ok_or_else(|| "negative assertion source has no proxy".to_string())?;
            let target_proxy = *native.individuals[target]
                .proxies
                .first()
                .ok_or_else(|| "negative assertion target has no proxy".to_string())?;
            negative_clauses.push(HtClause {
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
            });
        }

        if allow_rules && !rules.is_empty() {
            let (non_simple, proper_chain_roles) = compute_non_simple_roles(tin);
            let data_role_set: HashSet<&str> = data_roles.iter().map(String::as_str).collect();
            let neg_assert_non_simple: HashSet<usize> = native
                .negative_role_assertions
                .iter()
                .map(|&(r, _, _)| r)
                .filter(|r| non_simple.contains(r))
                .collect();
            // Super-role closure for checking whether a head role reaches a
            // non-simple negative role assertion.
            let mut super_adj: HashMap<usize, Vec<usize>> = HashMap::new();
            for clause in &tin.clauses {
                let mut body_r = None;
                let mut body_count = 0usize;
                for atom in &clause.body {
                    if let HAtom::Role { r, .. } = atom {
                        body_r = Some(*r);
                        body_count += 1;
                    }
                }
                if body_count == 1 {
                    let sub = body_r.unwrap();
                    for atom in &clause.head {
                        if let HAtom::Role { r: sup, .. } = atom {
                            if *sup != sub {
                                super_adj.entry(sub).or_default().push(*sup);
                            }
                        }
                    }
                }
            }
            let reaches_neg_non_simple = |start: usize| -> bool {
                if neg_assert_non_simple.is_empty() {
                    return false;
                }
                let mut seen = HashSet::new();
                let mut stack = vec![start];
                while let Some(r) = stack.pop() {
                    if !seen.insert(r) {
                        continue;
                    }
                    if neg_assert_non_simple.contains(&r) {
                        return true;
                    }
                    if let Some(nexts) = super_adj.get(&r) {
                        stack.extend(nexts.iter().copied());
                    }
                }
                false
            };

            let mut compiled_rules = Vec::with_capacity(rules.len());
            for (rule_idx, rule) in rules.iter().enumerate() {
                let mut var_ids: HashMap<String, usize> = HashMap::new();
                let mut resolve_term = |term: &JRuleTerm| -> Result<NativeRuleTermJson, String> {
                    match term {
                        JRuleTerm::Var { name } => {
                            let next = var_ids.len();
                            let id = *var_ids.entry(name.clone()).or_insert(next);
                            if id >= NATIVE_RULE_MAX_VARS {
                                return Err(format!(
                                    "DL-safe rule #{rule_idx} exceeds {NATIVE_RULE_MAX_VARS} variables"
                                ));
                            }
                            Ok(NativeRuleTermJson::Var(id))
                        }
                        JRuleTerm::Ind { name } => {
                            let canonical = quotient_rename
                                .and_then(|ren| ren.get(name))
                                .map(String::as_str)
                                .unwrap_or(name.as_str());
                            let &ind = individual_ids.get(canonical).ok_or_else(|| {
                                format!(
                                    "DL-safe rule #{rule_idx} constant {name} is unresolved in native ABox"
                                )
                            })?;
                            Ok(NativeRuleTermJson::Ind(ind))
                        }
                    }
                };

                let mut body = Vec::with_capacity(rule.body.len());
                let mut vacuous_body = false;
                for atom in &rule.body {
                    match atom {
                        JRuleAtom::Class { concept, term } => {
                            let t = resolve_term(term)?;
                            if matches!(concept.as_str(), "owl:Thing" | "Thing") {
                                continue;
                            }
                            if is_bottom(concept) {
                                vacuous_body = true;
                                break;
                            }
                            let cid = match concept_ids.get(concept) {
                                Some(&id) => id,
                                None if !is_internal(concept) => {
                                    let id = concepts.len();
                                    concepts.push(concept.clone());
                                    concept_ids.insert(concept.clone(), id);
                                    id
                                }
                                None => {
                                    return Err(format!(
                                        "DL-safe rule #{rule_idx} body concept {concept} is unresolved"
                                    ));
                                }
                            };
                            body.push(NativeRuleAtomJson::Class {
                                concept: cid,
                                term: t,
                            });
                        }
                        JRuleAtom::Role {
                            role,
                            source,
                            target,
                        } => {
                            if is_universal_object_role(role)
                                || role.ends_with("bottomObjectProperty")
                                || data_role_set.contains(role.as_str())
                            {
                                return Err(format!(
                                    "DL-safe rule #{rule_idx} body role {role} is unsupported"
                                ));
                            }
                            let s = resolve_term(source)?;
                            let t = resolve_term(target)?;
                            let rid = match role_ids.get(role) {
                                Some(&id) => id,
                                None => {
                                    let id = roles.len();
                                    roles.push(role.clone());
                                    role_ids.insert(role.clone(), id);
                                    id
                                }
                            };
                            if non_simple.contains(&rid) {
                                return Err(format!(
                                    "DL-safe rule #{rule_idx} body role {role} is non-simple"
                                ));
                            }
                            body.push(NativeRuleAtomJson::Role {
                                role: rid,
                                source: s,
                                target: t,
                            });
                        }
                        JRuleAtom::Same { left, right } => {
                            let l = resolve_term(left)?;
                            let r = resolve_term(right)?;
                            body.push(NativeRuleAtomJson::Same { left: l, right: r });
                        }
                        JRuleAtom::Diff { left, right } => {
                            let l = resolve_term(left)?;
                            let r = resolve_term(right)?;
                            body.push(NativeRuleAtomJson::Diff { left: l, right: r });
                        }
                    }
                }
                if vacuous_body {
                    continue;
                }
                if body.len() > 64 {
                    return Err(format!(
                        "DL-safe rule #{rule_idx} has {} body atoms (limit 64)",
                        body.len()
                    ));
                }

                let orig_head_nonempty = !rule.head.is_empty();
                let mut head = Vec::with_capacity(rule.head.len());
                let mut head_has_bottom = false;
                for atom in &rule.head {
                    match atom {
                        JRuleAtom::Class { concept, term } => {
                            let t = resolve_term(term)?;
                            if matches!(concept.as_str(), "owl:Thing" | "Thing") {
                                continue;
                            }
                            if is_bottom(concept) {
                                head_has_bottom = true;
                                continue;
                            }
                            let cid = match concept_ids.get(concept) {
                                Some(&id) => id,
                                None if !is_internal(concept) => {
                                    let id = concepts.len();
                                    concepts.push(concept.clone());
                                    concept_ids.insert(concept.clone(), id);
                                    id
                                }
                                None => {
                                    return Err(format!(
                                        "DL-safe rule #{rule_idx} head concept {concept} is unresolved"
                                    ));
                                }
                            };
                            head.push(NativeRuleAtomJson::Class {
                                concept: cid,
                                term: t,
                            });
                        }
                        JRuleAtom::Role {
                            role,
                            source,
                            target,
                        } => {
                            if is_universal_object_role(role)
                                || role.ends_with("bottomObjectProperty")
                                || data_role_set.contains(role.as_str())
                            {
                                return Err(format!(
                                    "DL-safe rule #{rule_idx} head role {role} is unsupported"
                                ));
                            }
                            let s = resolve_term(source)?;
                            let t = resolve_term(target)?;
                            let rid = match role_ids.get(role) {
                                Some(&id) => id,
                                None => {
                                    let id = roles.len();
                                    roles.push(role.clone());
                                    role_ids.insert(role.clone(), id);
                                    id
                                }
                            };
                            if proper_chain_roles.contains(&rid) || reaches_neg_non_simple(rid) {
                                return Err(format!(
                                    "DL-safe rule #{rule_idx} head role {role} interacts with proper role chain or non-simple negative assertion"
                                ));
                            }
                            head.push(NativeRuleAtomJson::Role {
                                role: rid,
                                source: s,
                                target: t,
                            });
                        }
                        JRuleAtom::Same { left, right } => {
                            let l = resolve_term(left)?;
                            let r = resolve_term(right)?;
                            head.push(NativeRuleAtomJson::Same { left: l, right: r });
                        }
                        JRuleAtom::Diff { left, right } => {
                            let l = resolve_term(left)?;
                            let r = resolve_term(right)?;
                            head.push(NativeRuleAtomJson::Diff { left: l, right: r });
                        }
                    }
                }
                if head_has_bottom {
                    head.clear();
                } else if orig_head_nonempty && head.is_empty() {
                    // Every head atom was tautological `owl:Thing`.
                    continue;
                }
                compiled_rules.push(NativeRuleJson {
                    num_vars: var_ids.len(),
                    body,
                    head,
                });
            }
            native.rules = compiled_rules;
        }

        let mut nominals = tin.nominals.clone();
        let mut seen_nominals: HashSet<usize> = nominals.iter().copied().collect();
        for individual in &native.individuals {
            for &proxy in &individual.proxies {
                if seen_nominals.insert(proxy) {
                    nominals.push(proxy);
                }
            }
        }
        nominals.sort_unstable();
        nominals.dedup();
        native.complete = true;
        Ok((native, concepts, roles, negative_clauses, nominals))
    })();

    match resolved {
        Ok((native, concepts, roles, negative_clauses, nominals)) => {
            if let Some(axioms) = renamed_axioms {
                tin.source_axioms = axioms;
            }
            tin.concepts = concepts;
            tin.roles = roles;
            tin.clauses.extend(negative_clauses);
            tin.nominals = nominals;
            tin.native_abox = native;
            true
        }
        Err(detail) => {
            if quotient.is_some() || normalized_rule_meta.is_some() {
                // Fail closed with the source payload: no renamed/normalized state stays.
                tin.nominal_abox = source_meta.clone();
            }
            if std::env::var_os("KM_TIMING").is_some() {
                eprintln!("native ABox conversion declined: {detail}");
            }
            if has_nominal_input
                && !tin
                    .fenced
                    .iter()
                    .any(|fence| fence.reason == "incomplete-nominal-abox")
            {
                tin.fenced.push(Fenced {
                    reason: "incomplete-nominal-abox".into(),
                    detail,
                });
            }
            false
        }
    }
}

/// Quotient of a typed ABox by its `SameIndividual` assertions
/// (docs/HYBRID-CB-HT.md section 13).
///
/// The explicit equalities generate an equivalence relation `~` on the named
/// individuals. Every class gets one representative, its first member in
/// `meta.individuals` order, and `σ` maps each individual to it. The result
/// is `σ` applied to the whole typed ABox: one entry per class whose proxies,
/// class assertions and assertion markers are the union of its members'
/// (assertions renamed under `σ`), `same` empty, and `σ` applied to both ends
/// of every `DifferentIndividuals` pair and every positive and negative role
/// assertion. Role assertions that become equal under `σ` are kept once (the
/// native conversion declines repeated assertions, and a set of facts is
/// unchanged by repetition). A different pair inside one class becomes
/// `(r, r)`, which every consumer reads as an inconsistency.
///
/// Every proxy of a member stays on the merged entry, so a clause that names
/// the proxy `{b}` of a merged-away `b` denotes the representative's
/// singleton. `rename` is `σ` on individual names; callers apply it to every
/// other structure that names an individual (the source TBox).
///
/// Returns `None` when an equality names an individual without an entry; the
/// caller then declines as before.
pub(crate) fn quotient_same_individuals(
    meta: &crate::json_io::NominalAboxMeta,
) -> Option<(
    crate::json_io::NominalAboxMeta,
    std::collections::HashMap<String, String>,
)> {
    use std::collections::{HashMap, HashSet};
    let index: HashMap<&str, usize> = meta
        .individuals
        .iter()
        .enumerate()
        .map(|(i, entry)| (entry.individual.as_str(), i))
        .collect();
    if index.len() != meta.individuals.len() {
        return None;
    }
    let mut parent: Vec<usize> = (0..meta.individuals.len()).collect();
    fn find(parent: &mut [usize], mut item: usize) -> usize {
        while parent[item] != item {
            parent[item] = parent[parent[item]];
            item = parent[item];
        }
        item
    }
    for (left, right) in &meta.same {
        let left = *index.get(left.as_str())?;
        let right = *index.get(right.as_str())?;
        let (a, b) = (find(&mut parent, left), find(&mut parent, right));
        // Keep the smaller index as root: the representative is the first
        // member in entry order, independent of the order of `same`.
        if a != b {
            let (low, high) = if a < b { (a, b) } else { (b, a) };
            parent[high] = low;
        }
    }
    let mut rename: HashMap<String, String> = HashMap::new();
    let mut slot: HashMap<usize, usize> = HashMap::new();
    let mut out = crate::json_io::NominalAboxMeta {
        complete: meta.complete,
        unsupported: meta.unsupported.clone(),
        ..Default::default()
    };
    let mut seen_assertions: Vec<HashSet<(crate::frontend::syntax::Concept, String)>> = Vec::new();
    for i in 0..meta.individuals.len() {
        let root = find(&mut parent, i);
        if root != i {
            rename.insert(
                meta.individuals[i].individual.clone(),
                meta.individuals[root].individual.clone(),
            );
        }
    }
    let sigma = |name: &str| -> String { rename.get(name).cloned().unwrap_or_else(|| name.to_string()) };
    for (i, entry) in meta.individuals.iter().enumerate() {
        let root = find(&mut parent, i);
        let at = *slot.entry(root).or_insert_with(|| {
            out.individuals.push(crate::json_io::NominalIndividualMeta {
                individual: meta.individuals[root].individual.clone(),
                ..Default::default()
            });
            seen_assertions.push(HashSet::new());
            out.individuals.len() - 1
        });
        let target = &mut out.individuals[at];
        for proxy in &entry.proxies {
            if !target.proxies.contains(proxy) {
                target.proxies.push(proxy.clone());
            }
        }
        if entry.assertions.len() != entry.assertion_markers.len() {
            // Keep the mismatch visible to the conversion's own check.
            target.assertions.extend(entry.assertions.iter().map(|c| rename_concept_individuals(c, &rename)));
            target.assertion_markers.extend(entry.assertion_markers.iter().cloned());
            continue;
        }
        for (concept, marker) in entry.assertions.iter().zip(&entry.assertion_markers) {
            let concept = rename_concept_individuals(concept, &rename);
            if seen_assertions[at].insert((concept.clone(), marker.clone())) {
                target.assertions.push(concept);
                target.assertion_markers.push(marker.clone());
            }
        }
    }
    let mut seen_different = HashSet::new();
    for (left, right) in &meta.different {
        let pair = (sigma(left), sigma(right));
        let key = if pair.0 <= pair.1 { pair.clone() } else { (pair.1.clone(), pair.0.clone()) };
        if seen_different.insert(key) {
            out.different.push(pair);
        }
    }
    let rename_roles = |assertions: &[crate::json_io::NominalRoleAssertionMeta]| {
        let mut seen = HashSet::new();
        let mut kept = Vec::with_capacity(assertions.len());
        for assertion in assertions {
            let renamed = crate::json_io::NominalRoleAssertionMeta {
                role: assertion.role.clone(),
                source: sigma(&assertion.source),
                target: sigma(&assertion.target),
            };
            if seen.insert((renamed.role.clone(), renamed.source.clone(), renamed.target.clone())) {
                kept.push(renamed);
            }
        }
        kept
    };
    out.role_assertions = rename_roles(&meta.role_assertions);
    out.negative_role_assertions = rename_roles(&meta.negative_role_assertions);
    Some((out, rename))
}

/// `σ` on the individual names of a source concept (`Concept::Nominal`).
pub(crate) fn rename_concept_individuals(
    concept: &crate::frontend::syntax::Concept,
    rename: &std::collections::HashMap<String, String>,
) -> crate::frontend::syntax::Concept {
    use crate::frontend::syntax::Concept;
    if rename.is_empty() {
        return concept.clone();
    }
    match concept {
        Concept::Nominal(name) => Concept::Nominal(rename.get(name).cloned().unwrap_or_else(|| name.clone())),
        Concept::Name(_) | Concept::Top | Concept::Bottom | Concept::HasSelf(_) => concept.clone(),
        Concept::Not(inner) => Concept::Not(Box::new(rename_concept_individuals(inner, rename))),
        Concept::And(items) => Concept::And(items.iter().map(|c| rename_concept_individuals(c, rename)).collect()),
        Concept::Or(items) => Concept::Or(items.iter().map(|c| rename_concept_individuals(c, rename)).collect()),
        Concept::Exists(role, inner) => Concept::Exists(role.clone(), Box::new(rename_concept_individuals(inner, rename))),
        Concept::Forall(role, inner) => Concept::Forall(role.clone(), Box::new(rename_concept_individuals(inner, rename))),
        Concept::AtLeast(n, role, inner) => Concept::AtLeast(*n, role.clone(), Box::new(rename_concept_individuals(inner, rename))),
        Concept::AtMost(n, role, inner) => Concept::AtMost(*n, role.clone(), Box::new(rename_concept_individuals(inner, rename))),
    }
}

// ---------------------------------------------------------------------------
// name helpers (consistent with `calc::is_internal_concept` and `orchestrate::is_bottom`)
// ---------------------------------------------------------------------------
pub(crate) fn is_bottom(n: &str) -> bool {
    matches!(
        n,
        "owl:Nothing" | "http://www.w3.org/2002/07/owl#Nothing" | "\u{22A5}"
    )
}
pub(crate) fn is_internal(n: &str) -> bool {
    crate::calc::is_internal_concept(n)
        || (is_reserved_vocabulary_curie(n) && !is_bottom(n))
        || n == "http://www.w3.org/2002/07/owl#Thing"
        || n == "\u{22A4}"
}

/// True for OWL/RDF/RDFS/XSD/XML builtin vocabulary written in CURIE form
/// (`owl:Thing`, `rdfs:Literal`, `xsd:integer`, …).
///
/// The bridge's classification universe uses [`is_internal`] to drop synthetic
/// frontend markers and builtin vocabulary. It previously treated ANY name
/// containing a `:` as internal, but a real class localname may legitimately
/// contain a colon (URN class IRIs like `urn:example:Foo` for which `short`
/// strips no `#`/`/`, or colon-bearing fragments like `#Part:Whole`). Matching
/// every colon silently excluded such a class from the universe, so no
/// subsumption `X ⊑ ThatClass` was ever emitted and the drop was not counted as
/// unsound or incomplete. Konclude never approximates this away, and the
/// frontend's own internal-name predicate (`iri::reserved_internal_prefix`) is
/// prefix-based, not colon-based. Match only the reserved vocabulary prefixes,
/// which are exactly the builtins the heuristic intends to exclude.
fn is_reserved_vocabulary_curie(s: &str) -> bool {
    matches!(
        s.split_once(':'),
        Some(("owl" | "rdf" | "rdfs" | "xsd" | "xml", _))
    )
}

/// RBox fence reasons whose axiom is still carried EXACTLY by the emitted DL
/// clauses, so fencing the side-channel row loses no semantics:
/// `IrreflexiveObjectProperty` (`R(x,x) → ⊥`), `ReflexiveObjectProperty` (the
/// `R(x,x)` fact) and a complex `ObjectPropertyDomain`/`ObjectPropertyRange` on
/// a NAMED role (`∃R.⊤ ⊑ C` / `⊤ ⊑ ∀R.C`, clausified by `parse.rs`).
///
/// `role-constraint` is deliberately absent: `rbox.rs` uses that one reason for
/// both `AsymmetricObjectProperty` (clausified) and `DisjointObjectProperties`
/// (dropped), so the normalized row cannot tell them apart and must fail
/// closed. `role-chain`, `inverse-role`, `inverse-functional` and
/// `incomplete-nominal-abox` are real representation gaps and also fail closed.
///
/// One shape shares the `complex-domain`/`complex-range` reason without a
/// clause: a ⊥ class (`domain(R) = owl:Nothing`), which `rbox.rs` fences and
/// `parse.rs` does not clausify. Admitting it can only LOSE an entailment, and
/// the source certificate declines it outright, so no automatic route reaches
/// the cardinality arm through it.
pub(crate) fn is_clause_retained_fence(reason: &str) -> bool {
    matches!(
        reason,
        "irreflexivity" | "reflexivity" | "complex-domain" | "complex-range"
    )
}

fn is_universal_object_role(role: &str) -> bool {
    matches!(
        role,
        "owl:topObjectProperty"
            | "http://www.w3.org/2002/07/owl#topObjectProperty"
            | "owl:bottomObjectProperty"
            | "http://www.w3.org/2002/07/owl#bottomObjectProperty"
    )
}

/// Recheck the source-profile certificate against the exact normalized inputs
/// handed to the HT converter. The check is deliberately conservative:
/// subroles and equivalences are treated as undirected dependencies, every
/// role in a chain component is rejected for cardinality, and any inline
/// `ObjectInverseOf` (`__inv__`) or malformed RBox row declines.
///
/// This is not an "inert inverse" test. Every accepted inverse pair is still
/// compiled below into both swapped-orientation role clauses. The certificate
/// only establishes that a number restriction cannot apply to an inverse,
/// inverse-connected, chained, or transitive role. Under that condition the
/// SHOQ o/number rules and the inverse-aware SHIQ blocking compose without the
/// otherwise-required Konclude NN/NI nominal-predecessor rule.
fn normalized_inverse_cardinality_role_separable(
    clauses: &[JClause],
    rbox: Option<&[Vec<String>]>,
    cardinalities: &[crate::json_io::CardMeta],
) -> bool {
    // A universal object role is admitted in exactly one shape: WRITE-ONLY.
    // `SubObjectPropertyOf(R, owl:topObjectProperty)` is a tautology, and the
    // frontend compiles it into the ordinary bridge clause `R(x,y) → U(x,y)`.
    // When `U` never occurs in a clause BODY, carries no number restriction and
    // no RBox row other than that super-role position, nothing can read the
    // edges it writes, so it constrains no derivation and cannot supply an
    // NN/NI premise. Any other occurrence (a body atom, a counted role, a
    // domain/range/inverse/chain row) still declines: the frontend does not
    // interpret `U` as the universal connection, so reasoning over it would be
    // an approximation.
    if cardinalities.is_empty()
        || cardinalities
            .iter()
            .any(|cardinality| is_universal_object_role(&cardinality.role))
        || clauses.iter().any(|clause| {
            clause.body.iter().any(|atom| {
                matches!(atom, JAtom::Role { role, .. }
                    if role.starts_with("__inv__") || is_universal_object_role(role))
            }) || clause.head.iter().any(|atom| {
                matches!(atom, JAtom::Role { role, .. }
                    if role.starts_with("__inv__"))
            })
        })
    {
        return false;
    }

    // CardMeta is deliberately optional for source FunctionalObjectProperty
    // (normalise.rs emits it only under KM_HT_CARD_FN). Recover every clausal
    // number role as well: a functional / inverse-functional / ≤n clause has
    // an Eq head and its counted roles in the body. An Eq-head without a role
    // is outside this certificate (e.g. ground equality) and fails closed.
    let mut number_roles: HashSet<&str> = cardinalities
        .iter()
        .map(|cardinality| cardinality.role.as_str())
        .collect();
    for clause in clauses {
        if clause
            .head
            .iter()
            .any(|atom| matches!(atom, JAtom::Eq { .. }))
        {
            let mut saw_role = false;
            for role in clause.body.iter().filter_map(|atom| match atom {
                JAtom::Role { role, .. } => Some(role.as_str()),
                _ => None,
            }) {
                saw_role = true;
                number_roles.insert(role);
            }
            if !saw_role {
                return false;
            }
        }
    }

    let Some(rbox) = rbox else {
        return false;
    };
    let mut dependencies: HashMap<&str, HashSet<&str>> = HashMap::new();
    let mut inverse_roles: HashSet<&str> = HashSet::new();
    let mut non_simple_roles: HashSet<&str> = HashSet::new();
    let mut saw_inverse = false;
    let mut invalid = false;

    fn connect<'a>(
        left: &'a str,
        right: &'a str,
        dependencies: &mut HashMap<&'a str, HashSet<&'a str>>,
    ) {
        dependencies.entry(left).or_default().insert(right);
        dependencies.entry(right).or_default().insert(left);
    }
    for axiom in rbox {
        match axiom.first().map(String::as_str) {
            Some("inverse") if axiom.len() == 3 => {
                let left = axiom[1].as_str();
                let right = axiom[2].as_str();
                if is_universal_object_role(left) || is_universal_object_role(right) {
                    invalid = true;
                    continue;
                }
                inverse_roles.insert(left);
                inverse_roles.insert(right);
                connect(left, right, &mut dependencies);
                saw_inverse = true;
            }
            Some("subrole") if axiom.len() == 3 => {
                if is_universal_object_role(&axiom[1]) {
                    invalid = true;
                    continue;
                }
                if is_universal_object_role(&axiom[2]) {
                    // `R ⊑ owl:topObjectProperty` is a tautology and the clause
                    // scan above already proved the universal role is never
                    // read. It adds no role-role dependency: leave the sub-role
                    // in its own component.
                    continue;
                }
                connect(&axiom[1], &axiom[2], &mut dependencies);
            }
            Some("chain") if axiom.len() == 4 => {
                let roles = [axiom[1].as_str(), axiom[2].as_str(), axiom[3].as_str()];
                if roles.iter().any(|role| is_universal_object_role(role)) {
                    invalid = true;
                    continue;
                }
                for role in roles {
                    non_simple_roles.insert(role);
                    connect(roles[0], role, &mut dependencies);
                }
            }
            Some("transitive") if axiom.len() == 2 => {
                if is_universal_object_role(&axiom[1]) {
                    invalid = true;
                    continue;
                }
                non_simple_roles.insert(axiom[1].as_str());
            }
            Some("domain" | "range") if axiom.len() == 3 => {
                if is_universal_object_role(&axiom[1]) {
                    invalid = true;
                }
                // These clauses are emitted exactly below. They connect a role
                // to a class label, not two role components, so they do not
                // create an NN/NI number-role premise.
            }
            Some("fenced") if axiom.len() >= 3 && axiom[1].as_str() == "symmetric-role" => {
                let role = axiom[2].as_str();
                if is_universal_object_role(role) {
                    invalid = true;
                    continue;
                }
                inverse_roles.insert(role);
                saw_inverse = true;
            }
            Some("fenced") if axiom.len() >= 3 && is_clause_retained_fence(axiom[1].as_str()) => {
                // Clause-retained role constraints. `rbox.rs` records these
                // rows because the FIRST-CLASS RBox channel cannot represent
                // them, but `parse.rs`/`normalise.rs` still clausify the axiom
                // exactly: irreflexivity is `R(x,x) → ⊥`, reflexivity is the
                // `R(x,x)` fact, and a complex domain/range on a named role is
                // the ordinary `∃R.⊤ ⊑ C` / `⊤ ⊑ ∀R.C` inclusion. The Ht
                // therefore consumes the full semantics from the clause set.
                // Like `domain`/`range` above they constrain a role against
                // classes (or against itself), never two role components, so
                // they create no NN/NI number-role premise. The source
                // certificate additionally proves the constrained role is
                // outside the number-role component.
            }
            // These shapes either combine inverse and number directly or are
            // not represented by the exact first-class RBox machinery.
            Some("fenced") | Some(_) | None => invalid = true,
        }
    }
    if invalid || !saw_inverse {
        return false;
    }

    let mut seen: HashSet<&str> = HashSet::new();
    let mut pending: Vec<&str> = number_roles.into_iter().collect();
    while let Some(role) = pending.pop() {
        if !seen.insert(role) {
            continue;
        }
        if role.starts_with("__inv__")
            || is_universal_object_role(role)
            || inverse_roles.contains(role)
            || non_simple_roles.contains(role)
        {
            return false;
        }
        if let Some(neighbours) = dependencies.get(role) {
            pending.extend(neighbours.iter().copied());
        }
    }
    true
}

// ===========================================================================
// KM_ROLE_AUTOMATON: ∃R.C reachability closure over named classes.
//
// Konclude compiles transitive roles + role chains + the sub-role hierarchy
// into a per-role automaton and propagates `∃R.C` through it at runtime via
// a per-node per-role reapply queue that re-fires on every newly-created edge
// (incl. generated successors) — CRoleChainAutomataTransformationPreProcess +
// applyALLRule.  KM's shared-filler QoSat model cannot fire that forward push
// across a shared/generated successor soundly (the r-Succ gap), so the marker
// `__trans__R__C` that propagates `∃R.C ⊑ D` consumers up a transitive R never
// reaches the root on chain-composed routes (ore_ont_14817: 71 missing
// `X ⊑ ∃develops_from.UBERON_0000926` subsumptions).
//
// This pass closes that gap with a SOUND, FINITE preprocessing closure over
// named classes, mirroring what Konclude's automaton derives at runtime:
//   - transitivity of R:     A ⊑ ∃R.B ∧ B ⊑ ∃R.C  ⟹  A ⊑ ∃R.C
//   - chain R1∘R2 ⊑ R:       A ⊑ ∃R1.B ∧ B ⊑ ∃R2.C  ⟝  A ⊑ ∃R.C
//   - sub-role S ⊑ R:        A ⊑ ∃S.C  ⟝  A ⊑ ∃R.C
// Each derived `A ⊑ ∃R.C` is emitted as marker-seed + consumer clauses using
// the existing `__trans__R__C` predicate name, so the in-engine propagation
// rides the SAME predicate (monotone, sound).  Named-to-named only (finite).
// ===========================================================================
fn role_automaton_exist_reachability(
    ht: &[HtClause],
    ids: &mut Ids,
    inverse_pairs: &[(String, String)],
) -> Vec<HtClause> {
    use std::collections::{HashMap, HashSet};
    let nc = ids.con_names.len();
    let nr = ids.rol_names.len();

    // -- detect transitive roles + chains from the rbox + marker clauses --
    // Transitivity is not a raw `R∘R⊑R` clause (filtered by the frontend
    // `is_chain_axiom`); it lives as the marker-propagation clause
    // `R(x,y) ∧ __trans__R__C(y) → __trans__R__C(x)`.  Re-detect it: every
    // `__trans__R__…` marker name names a transitive role R.  Chains are the
    // `__chain__S__…` / `__cmpp__S__P` / `__cmpc__S__P` markers (the frontend
    // `chain_clauses` / `transitive_chain_compose_clauses` emission), but
    // those encode the chain's CONSUMER side, not the (R1,R2,R) triple — so
    // for the chain join we instead scan the 2-role-body/1-role-head clauses
    // that survived (the frontend emits those for non-transitive chains).
    let mut trans: HashSet<usize> = HashSet::new();
    let mut chains: Vec<(usize, usize, usize)> = Vec::new(); // (r1,r2,r)
    let mut sub_super: HashMap<usize, Vec<usize>> = HashMap::new();
    // transitive roles from marker names
    for (i, n) in ids.con_names.iter().enumerate() {
        if let Some(rest) = n.strip_prefix("__trans__") {
            // format: __trans__R__C  (R is the role name, C the filler)
            if let Some(idx) = rest.find("__") {
                let rname = &rest[..idx];
                if let Some(&rid) = ids.rol_id.get(rname) {
                    trans.insert(rid);
                }
            }
        }
    }
    // chains + sub-roles from the clause set
    for c in ht {
        let rb: Vec<&HAtom> = c
            .body
            .iter()
            .filter(|a| matches!(a, HAtom::Role { .. }))
            .collect();
        if c.body.len() == 2
            && c.head.len() == 1
            && matches!(c.body[0], HAtom::Role { .. })
            && matches!(c.body[1], HAtom::Role { .. })
            && matches!(c.head[0], HAtom::Role { .. })
        {
            if let (
                HAtom::Role {
                    r: r1,
                    s: r1s,
                    t: r1t,
                },
                HAtom::Role {
                    r: r2,
                    s: r2s,
                    t: r2t,
                },
                HAtom::Role {
                    r: hr,
                    s: hs,
                    t: ht_,
                },
            ) = (rb[0], rb[1], &c.head[0])
            {
                let (fr, fs, sr, st) = if r1t == r2s {
                    (*r1, *r1s, *r2, *r2t)
                } else if r2t == r1s {
                    (*r2, *r2s, *r1, *r1t)
                } else {
                    continue;
                };
                if *hs == fs && *ht_ == st && fs != st && !(fr == sr && sr == *hr) {
                    chains.push((fr, sr, *hr));
                }
            }
            continue;
        }
        // sub-role S⊑R: body=[Role S x y], head=[Role R x y]
        if c.body.len() == 1
            && c.head.len() == 1
            && matches!(c.body[0], HAtom::Role { .. })
            && matches!(c.head[0], HAtom::Role { .. })
        {
            if let (
                HAtom::Role {
                    r: sr,
                    s: ss,
                    t: st,
                },
                HAtom::Role {
                    r: hr,
                    s: hs,
                    t: ht_,
                },
            ) = (rb[0], &c.head[0])
            {
                if *ss == *hs && *st == *ht_ && *ss != *st && sr != hr {
                    sub_super.entry(*sr).or_default().push(*hr);
                }
            }
        }
    }
    if trans.is_empty() && chains.is_empty() {
        return Vec::new();
    }
    if std::env::var_os("KM_HT_STATS").is_some() {
        eprintln!(
            "cb_to_ht [role-automaton] trans={} chains={} subroles={} nc={} nr={}",
            trans.len(),
            chains.len(),
            sub_super.len(),
            nc,
            nr
        );
    }

    // -- concept subsumption graph (A ⊑ B from A(x)→B(x) concept-only clauses) --
    // used to resolve the absorbed definer chains around ∃R.C.
    let mut sub: HashMap<usize, Vec<usize>> = HashMap::new();
    for c in ht {
        if c.body.len() == 1
            && c.head.len() == 1
            && matches!(
                c.body[0],
                HAtom::Concept {
                    neg: false,
                    t: 0,
                    ..
                }
            )
            && matches!(
                c.head[0],
                HAtom::Concept {
                    neg: false,
                    t: 0,
                    ..
                }
            )
        {
            if let (HAtom::Concept { c: a, .. }, HAtom::Concept { c: b, .. }) =
                (&c.body[0], &c.head[0])
            {
                if a != b {
                    sub.entry(*a).or_default().push(*b);
                }
            }
        }
    }
    // transitive closure of subsumption (per-start BFS; nc is bounded by named set)
    let sub_close = |start: usize| -> HashSet<usize> {
        let mut out = HashSet::new();
        let mut st = vec![start];
        while let Some(u) = st.pop() {
            for &v in sub.get(&u).map(|x| x.as_slice()).unwrap_or(&[]) {
                if out.insert(v) {
                    st.push(v);
                }
            }
        }
        out
    };
    // reverse subsumption graph (subclasses): rsub[B] = {A : A ⊑ B}.  Used to
    // resolve the named sources `A ⊑* D` of an absorbed exists-introducer `D ⊑ ∃R.F`.
    let mut rsub: HashMap<usize, Vec<usize>> = HashMap::new();
    for (&a, sups) in sub.iter() {
        for &b in sups {
            rsub.entry(b).or_default().push(a);
        }
    }
    let rsub_close = |start: usize| -> HashSet<usize> {
        let mut out = HashSet::new();
        let mut st = vec![start];
        while let Some(u) = st.pop() {
            for &v in rsub.get(&u).map(|x| x.as_slice()).unwrap_or(&[]) {
                if out.insert(v) {
                    st.push(v);
                }
            }
        }
        out
    };
    // super-role closure (reflexive-transitive)
    let super_close = |r: usize| -> HashSet<usize> {
        let mut out = HashSet::new();
        out.insert(r);
        let mut st = vec![r];
        while let Some(u) = st.pop() {
            for &v in sub_super.get(&u).map(|x| x.as_slice()).unwrap_or(&[]) {
                if out.insert(v) {
                    st.push(v);
                }
            }
        }
        out
    };

    // -- ∃R.C introducers: A ⊑ ∃R.C, resolving definer chains --
    // An exists-head clause `D(x) → ∃R.F(x)` where D is a definer reachable
    // from a named A (A ⊑* D), and F is a definer reaching named Cs (F ⊑* C).
    // Collect (A_named, R, C_named) for every named A that ⊑* D and named C ⊑* F.
    // exists-head clauses: body=[Concept D t:0], head contains Exist{r,c,t:0}
    let mut exists_heads: Vec<(usize, usize, usize)> = Vec::new(); // (D, R, F)
    for c in ht {
        if c.body.len() != 1
            || !matches!(
                c.body[0],
                HAtom::Concept {
                    neg: false,
                    t: 0,
                    ..
                }
            )
        {
            continue;
        }
        if let HAtom::Concept { c: d, .. } = c.body[0] {
            for h in &c.head {
                if let HAtom::Exist {
                    r,
                    neg: false,
                    c: f,
                    t: 0,
                } = h
                {
                    exists_heads.push((d, *r, *f));
                }
            }
        }
    }
    // For each exists-head (D,R,F): the named sources A with A ⊑* D, and named
    // fillers C with F ⊑* C.  Cache the closures.
    let mut src_cache: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut fil_cache: HashMap<usize, Vec<usize>> = HashMap::new();
    let named_sources = |d: usize, sc: &mut HashMap<usize, Vec<usize>>| -> Vec<usize> {
        // named A with A ⊑* D  (A is a subclass of D, reflexive): reverse
        // closure of D.  Includes D itself when D is named.
        if let Some(v) = sc.get(&d) {
            return v.clone();
        }
        let mut cls = rsub_close(d);
        cls.insert(d);
        let mut named: Vec<usize> = cls
            .into_iter()
            .filter(|&c| c < nc && !is_internal(&ids.con_names[c]))
            .collect();
        named.sort_unstable();
        named.dedup();
        sc.insert(d, named.clone());
        named
    };
    let named_fillers = |f: usize, fc: &mut HashMap<usize, Vec<usize>>| -> Vec<usize> {
        // named C with F ⊑* C  (C is a superclass of F, reflexive): forward
        // closure of F.  Includes F itself when F is named (reflexive ⊑).
        if let Some(v) = fc.get(&f) {
            return v.clone();
        }
        let mut cls = sub_close(f);
        cls.insert(f);
        let mut named: Vec<usize> = cls
            .into_iter()
            .filter(|&c| c < nc && !is_internal(&ids.con_names[c]))
            .collect();
        named.sort_unstable();
        named.dedup();
        fc.insert(f, named.clone());
        named
    };
    // intros: (A, R, C) for named A,C.  Also keep the (A,R,Fdef) form for the
    // chain join (the join is over the FILLER being a source of the next hop;
    // the named filler is the resolution target).
    let mut intros: HashSet<(usize, usize, usize)> = HashSet::new(); // (A, R, Cnamed)
                                                                     // by_rf for the fixpoint: (R, Cnamed) -> {Anamed}.  Use named throughout so
                                                                     // the closure is finite and the join is sound (A⊑∃R1.Bnamed, Bnamed⊑∃R2.C).
    let mut by_rf: HashMap<(usize, usize), HashSet<usize>> = HashMap::new();
    let mut _dbg_eh = 0u64;
    let mut _dbg_src0 = 0u64;
    for (d, r, f) in &exists_heads {
        _dbg_eh += 1;
        let srcs = named_sources(*d, &mut src_cache);
        if srcs.is_empty() {
            _dbg_src0 += 1;
        }
        let fils = named_fillers(*f, &mut fil_cache);
        for &a in &srcs {
            for &c in &fils {
                intros.insert((a, *r, c));
                by_rf.entry((*r, c)).or_default().insert(a);
            }
        }
    }
    if std::env::var_os("KM_HT_STATS").is_some() {
        eprintln!(
            "cb_to_ht [role-automaton] exists_heads={} src0={} intros0={}",
            _dbg_eh,
            _dbg_src0,
            intros.len()
        );
    }

    // -- ∃R.C consumers: ∃R.C ⊑ D — role-body + filler-concept-on-y clauses --
    // body=[Role R x y, Concept C y], head=[Concept D x].  Resolve definer
    // fillers: a consumer with filler-def F covers every named C ⊑* F.  And
    // sub-role: ∃S.C ⊑ D also covers ∃R.C ⊑ D when S ⊑* R.
    // (R, Cnamed) -> [Dnamed]
    let mut consumers: HashMap<(usize, usize), Vec<usize>> = HashMap::new();
    for c in ht {
        let rb: Vec<&HAtom> = c
            .body
            .iter()
            .filter(|a| matches!(a, HAtom::Role { .. }))
            .collect();
        if rb.len() != 1 || c.head.is_empty() {
            continue;
        }
        if let HAtom::Role { r, s: rs, t: rt } = rb[0] {
            if *rs != 0 || *rt == 0 {
                continue;
            }
            // single filler concept on y (=rt)
            let mut fil: Option<usize> = None;
            for a in &c.body {
                if let HAtom::Concept {
                    neg: false,
                    c: cc,
                    t,
                } = a
                {
                    if *t == *rt {
                        if fil.is_none() {
                            fil = Some(*cc);
                        } else {
                            fil = None;
                            break;
                        }
                    }
                }
            }
            let fdef = match fil {
                Some(f) => f,
                None => continue,
            };
            // head concepts on x (=0): named Ds
            let mut ds: Vec<usize> = Vec::new();
            for h in &c.head {
                if let HAtom::Concept {
                    neg: false,
                    c: cc,
                    t: 0,
                } = h
                {
                    if *cc < nc && !is_internal(&ids.con_names[*cc]) {
                        ds.push(*cc);
                    }
                }
            }
            if ds.is_empty() {
                continue;
            }
            // resolve filler: named Cs with C ⊑* fdef  (fdef is a definer above C)
            // NOTE: sub_close(fdef) gives concepts fdef subsumes; a named C with
            // C ⊑* fdef means fdef is in sub_close(C).  We need the reverse.  But
            // in the absorbed form the filler definer F satisfies F ⊑ C (F reaches
            // the named filler downward), so named_fillers(fdef) = sub_close(fdef)
            // filtered to named — that is what the exists side uses too.  Use the
            // same resolution for consistency.
            let fils = named_fillers(fdef, &mut fil_cache);
            for cf in fils {
                consumers
                    .entry((*r, cf))
                    .or_default()
                    .extend(ds.iter().copied());
            }
        }
    }

    // -- role-automaton two-step routes per super-role R --
    // (R1, R2) with R1∘R2 ⊑ U and U ⊑* R  ⟹  route for R.
    let mut two_step: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
    for (r1, r2, u) in &chains {
        for sup in super_close(*u) {
            two_step.entry(sup).or_default().push((*r1, *r2));
        }
    }
    for r in &trans {
        two_step.entry(*r).or_default().push((*r, *r));
    }

    // -- fixpoint closure --
    let mut changed = true;
    let mut iters = 0u32;
    while changed {
        changed = false;
        iters += 1;
        if iters > 2000 {
            break;
        }
        let snapshot = by_rf.clone();
        // two-step: A ⊑ ∃R1.B ∧ B ⊑ ∃R2.C ⟹ A ⊑ ∃R.C
        for (r, routes) in &two_step {
            for (r1, r2) in routes {
                // Bs with B ⊑ ∃R2.C: keys (R2, C) in snapshot
                let r2_cs: Vec<(usize, usize)> = snapshot
                    .keys()
                    .filter(|(rr, _)| rr == r2)
                    .cloned()
                    .collect();
                for (_, c) in r2_cs {
                    let bs = match snapshot.get(&(*r2, c)) {
                        Some(s) => s.iter().copied().collect::<Vec<_>>(),
                        None => continue,
                    };
                    for b in bs {
                        if let Some(as_) = snapshot.get(&(*r1, b)) {
                            for &a in as_ {
                                let set = by_rf.entry((*r, c)).or_default();
                                if set.insert(a) {
                                    intros.insert((a, *r, c));
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        // sub-role: A ⊑ ∃S.C ∧ S ⊑ R ⟹ A ⊑ ∃R.C
        for (s, sups) in &sub_super {
            for r in sups {
                let s_cs: Vec<(usize, usize)> =
                    snapshot.keys().filter(|(rr, _)| rr == s).cloned().collect();
                for (_, c) in s_cs {
                    let as_ = match snapshot.get(&(*s, c)) {
                        Some(s2) => s2.iter().copied().collect::<Vec<_>>(),
                        None => continue,
                    };
                    for a in as_ {
                        let set = by_rf.entry((*r, c)).or_default();
                        if set.insert(a) {
                            intros.insert((a, *r, c));
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    // -- emit marker-seed + consumer clauses --
    // marker name __trans__R__C  (id allocated via ids.cid, mirroring the
    // frontend transitivity_clauses name so the predicates coincide when both
    // fire).  The marker propagates via the existing in-engine clauses; here
    // we only SEED it on each named A that R-reaches C, and fan out consumers.
    let _ = inverse_pairs; // (inverse not needed; the role automaton is forward)
    let _ = nr;
    let mut out = Vec::new();
    let mut marker_cache: HashMap<(usize, usize), usize> = HashMap::new();
    let mut emitted: HashSet<(usize, usize, usize)> = HashSet::new();
    for (a, r, c) in &intros {
        if !emitted.insert((*a, *r, *c)) {
            continue;
        }
        let mid = *marker_cache.entry((*r, *c)).or_insert_with(|| {
            ids.cid(&format!(
                "__trans__{}__{}",
                ids.rol_names[*r], ids.con_names[*c]
            ))
        });
        // seed: A(x) → marker(x)
        out.push(HtClause {
            body: vec![HAtom::Concept {
                neg: false,
                c: *a,
                t: 0,
            }],
            head: vec![HAtom::Concept {
                neg: false,
                c: mid,
                t: 0,
            }],
        });
        // consumers: marker(x) → D(x) for each D with ∃R.C ⊑ D (incl. sub-role)
        let mut ds: Vec<usize> = Vec::new();
        if let Some(v) = consumers.get(&(*r, *c)) {
            ds.extend(v.iter().copied());
        }
        for (s, sups) in &sub_super {
            if sups.iter().any(|rr| rr == r) {
                if let Some(v) = consumers.get(&(*s, *c)) {
                    ds.extend(v.iter().copied());
                }
            }
        }
        ds.sort_unstable();
        ds.dedup();
        for d in ds {
            out.push(HtClause {
                body: vec![HAtom::Concept {
                    neg: false,
                    c: mid,
                    t: 0,
                }],
                head: vec![HAtom::Concept {
                    neg: false,
                    c: d,
                    t: 0,
                }],
            });
        }
    }
    out
}

fn term_is_fun(t: &JTerm) -> bool {
    matches!(t, JTerm::Fun { .. })
}
/// `f(x)` only (arg must be var x); else None.
fn fun_sym(t: &JTerm) -> Option<&str> {
    if let JTerm::Fun { function, arg } = t {
        if let JTerm::Var { name } = arg.as_ref() {
            if name == "x" {
                return Some(function);
            }
        }
    }
    None
}
fn atom_has_fun(a: &JAtom) -> bool {
    match a {
        JAtom::Concept { term, .. } => term_is_fun(term),
        JAtom::Role { source, target, .. } => term_is_fun(source) || term_is_fun(target),
        JAtom::Eq { .. } => true, // treat as non-ALC
    }
}
/// f(x) ≈ g(x) between two Skolem function terms -> (f, g), else None.
fn eq_fun_pair(a: &JAtom) -> Option<(String, String)> {
    if let JAtom::Eq { left, right } = a {
        if let (Some(fi), Some(fj)) = (fun_sym(left), fun_sym(right)) {
            return Some((fi.to_string(), fj.to_string()));
        }
    }
    None
}

/// KM_HT_CARD: is `c` part of the clausal cardinality expansion the frontend
/// `define` emitted for a card marker (now represented first-class in
/// `card_defs`)? Matches the three shapes `define` produces (`normalise.rs`):
///   (1) `≥n` Skolem intro: body `[Concept(m,x)]` (m ∈ `min_markers`), head has a
///       function term (`m → role(x,f_i(x))` / `m → filler(f_i(x))`);
///   (2) `≥n` distinctness: empty head, body carries an `m` concept (m ∈
///       `min_markers`) and an `Eq(f_i,f_j)` between Skolem terms;
///   (3) `≤n` definitional: non-empty all-`Eq` head, body carries an `m` concept
///       (m ∈ `max_markers`) — the `⋁ Eq` pigeonhole.
/// Every symbol, variable, function index, role, filler, atom order, and pair
/// order is checked against the corresponding `CardMeta`. Similar clauses are
/// retained, including the `≥n` recognition clause and excluded middle.
fn card_drop(c: &JClause, cardinalities: &[crate::json_io::CardMeta]) -> bool {
    cardinalities.iter().any(|definition| {
        if definition.min {
            exact_minimum_expansion_clause(c, definition)
        } else {
            exact_maximum_pigeonhole_clause(c, definition)
        }
    })
}

fn marker_x(atom: &JAtom, marker: &str) -> bool {
    matches!(atom,
        JAtom::Concept { concept, term: JTerm::Var { name } }
            if concept == marker && name == "x")
}

fn minimum_function_index(term: &JTerm, marker: &str, bound: u32) -> Option<u32> {
    let JTerm::Fun { function, arg } = term else {
        return None;
    };
    if !matches!(arg.as_ref(), JTerm::Var { name } if name == "x") {
        return None;
    }
    let prefix = format!("f_{marker}_");
    let index = function.strip_prefix(&prefix)?.parse::<u32>().ok()?;
    (index < bound).then_some(index)
}

fn exact_minimum_expansion_clause(clause: &JClause, definition: &crate::json_io::CardMeta) -> bool {
    if clause
        .body
        .first()
        .is_none_or(|atom| !marker_x(atom, &definition.marker))
    {
        return false;
    }
    // Q(x) -> R(x, f_i(x)) and Q(x) -> C(f_i(x)).
    if clause.body.len() == 1 && clause.head.len() == 1 {
        return match &clause.head[0] {
            JAtom::Role {
                role,
                source: JTerm::Var { name },
                target,
            } => {
                role == &definition.role
                    && name == "x"
                    && minimum_function_index(target, &definition.marker, definition.n).is_some()
            }
            JAtom::Concept { concept, term } => {
                concept == &definition.filler
                    && minimum_function_index(term, &definition.marker, definition.n).is_some()
            }
            _ => false,
        };
    }
    // Q(x) and f_i(x)=f_j(x) -> bottom, for one generated i<j pair.
    if clause.body.len() == 2 && clause.head.is_empty() {
        let JAtom::Eq { left, right } = &clause.body[1] else {
            return false;
        };
        let Some(left) = minimum_function_index(left, &definition.marker, definition.n) else {
            return false;
        };
        let Some(right) = minimum_function_index(right, &definition.marker, definition.n) else {
            return false;
        };
        return left < right;
    }
    false
}

fn exact_maximum_pigeonhole_clause(
    clause: &JClause,
    definition: &crate::json_io::CardMeta,
) -> bool {
    let Some(witness_count) = usize::try_from(definition.n)
        .ok()
        .and_then(|bound| bound.checked_add(1))
    else {
        return false;
    };
    let Some(expected_body_len) = witness_count.checked_mul(2).and_then(|n| n.checked_add(1))
    else {
        return false;
    };
    if clause.body.len() != expected_body_len || !marker_x(&clause.body[0], &definition.marker) {
        return false;
    }
    for index in 0..witness_count {
        let variable = format!("y{index}");
        if !matches!(&clause.body[1 + 2 * index],
            JAtom::Role {
                role,
                source: JTerm::Var { name: source },
                target: JTerm::Var { name: target },
            } if role == &definition.role && source == "x" && target == &variable)
            || !matches!(&clause.body[2 + 2 * index],
                JAtom::Concept { concept, term: JTerm::Var { name } }
                    if concept == &definition.filler && name == &variable)
        {
            return false;
        }
    }
    let Some(expected_head_len) = witness_count
        .checked_mul(witness_count.saturating_sub(1))
        .map(|n| n / 2)
    else {
        return false;
    };
    if clause.head.len() != expected_head_len {
        return false;
    }
    let mut position = 0;
    for left in 0..witness_count {
        for right in (left + 1)..witness_count {
            let left_name = format!("y{left}");
            let right_name = format!("y{right}");
            if !matches!(&clause.head[position],
                JAtom::Eq {
                    left: JTerm::Var { name: actual_left },
                    right: JTerm::Var { name: actual_right },
                } if actual_left == &left_name && actual_right == &right_name)
            {
                return false;
            }
            position += 1;
        }
    }
    true
}

/// KM_HT_CARD_DROP_EM (experimental): does `c` match the `⊤ → Q ∨ NQ`
/// excluded-middle RECOGNITION clause emitted for a card marker? Shape: empty
/// body, head is a disjunction of `Concept(_, x)` atoms, at least one of whose
/// concepts is a fresh card marker (`min`/`max`). Card markers are fresh `Q_`
/// names used only by their own restriction, so a genuine ontology covering
/// disjunction (`⊤ ⊑ A ⊔ B` over named classes) never matches.
fn em_recognition_drop(
    c: &JClause,
    min_markers: &std::collections::HashSet<String>,
    max_markers: &std::collections::HashSet<String>,
) -> bool {
    if !c.body.is_empty() || c.head.len() < 2 {
        return false;
    }
    let all_concept_x = c.head.iter().all(|a| {
        matches!(a,
        JAtom::Concept { term: JTerm::Var { name }, .. } if name == "x")
    });
    if !all_concept_x {
        return false;
    }
    c.head.iter().any(|a| matches!(a,
        JAtom::Concept { concept, .. } if min_markers.contains(concept) || max_markers.contains(concept)))
}

/// KM_HT_CARD_GUARD_EM (experimental, Konclude/HermiT lazy unfolding of
/// recognition): rather than dropping the `⊤ → Q ∨ NQ` cardinality-RECOGNITION
/// excluded middle (which loses recognition completeness), GUARD it by the real
/// (non-marker) concepts that co-occur with Q in the bodies that CONSUME Q. A
/// node can only contribute to a recognition derivation `Q ⊓ g1 ⊓ … → H` when it
/// already carries the real triggers g1…; emitting `g1 ⊓ … → Q ∨ NQ` fires the
/// branch only there instead of on every node. Sound because the ≤n/≥n SEMANTICS
/// are enforced first-class by `card_defs`, independent of the recognition
/// markers; the excluded middle is pure recognition. Complete because the guard
/// uses only the real co-triggers (a SUPERSET of when the full marker-bearing
/// body holds), so the branch fires wherever a recognition could fire. Markers
/// never alias real classes (fresh `Q_`), so a genuine covering disjunction is
/// untouched. NOTE: gives no reduction when the triggers are UBIQUITOUS in a
/// dense cardinality model (every molecule node is a CarbonAtom — ore_ont_10019
/// still does not converge); for those the deterministic propagation recognition
/// is required. Kept (gated, inert) for the onts where triggers are sparse.
fn guard_em_transform(
    clauses: &[JClause],
    min_markers: &std::collections::HashSet<String>,
    max_markers: &std::collections::HashSet<String>,
) -> Vec<JClause> {
    let is_marker = |c: &str| min_markers.contains(c) || max_markers.contains(c);
    // marker -> distinct real-concept guard sets harvested from its consumer bodies.
    let mut guards: HashMap<String, Vec<Vec<String>>> = HashMap::new();
    for c in clauses {
        let body_markers: Vec<&String> = c
            .body
            .iter()
            .filter_map(|a| match a {
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } if name == "x" && is_marker(concept) => Some(concept),
                _ => None,
            })
            .collect();
        if body_markers.is_empty() {
            continue;
        }
        let mut g: Vec<String> = c
            .body
            .iter()
            .filter_map(|a| match a {
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } if name == "x" && !is_marker(concept) => Some(concept.clone()),
                _ => None,
            })
            .collect();
        // Skip the marker's OWN expansion clauses (body = just the marker, e.g.
        // `Q → ∃r.F` / `Q ∧ (f_i=f_j) → ⊥`): no real co-trigger, downstream of the
        // split, not recognition consumers. Their empty guard would force the
        // unguarded fallback and defeat the transform.
        if g.is_empty() {
            continue;
        }
        g.sort();
        g.dedup();
        for m in body_markers {
            let e = guards.entry(m.clone()).or_default();
            if !e.contains(&g) {
                e.push(g.clone());
            }
        }
    }
    let mut out: Vec<JClause> = Vec::with_capacity(clauses.len());
    for c in clauses {
        if !em_recognition_drop(c, min_markers, max_markers) {
            out.push(c.clone());
            continue;
        }
        let mut gsets: Vec<Vec<String>> = Vec::new();
        let mut any_consumer = false;
        for a in &c.head {
            if let JAtom::Concept { concept, .. } = a {
                if let Some(gs) = guards.get(concept) {
                    any_consumer = true;
                    for g in gs {
                        if !gsets.contains(g) {
                            gsets.push(g.clone());
                        }
                    }
                }
            }
        }
        if !any_consumer {
            // recognition marker never consumed in any body ⇒ the split is dead.
            continue;
        }
        if gsets.iter().any(|g| g.is_empty()) {
            out.push(c.clone());
            continue;
        }
        for g in &gsets {
            let body: Vec<JAtom> = g
                .iter()
                .map(|cn| JAtom::Concept {
                    concept: cn.clone(),
                    term: JTerm::Var {
                        name: "x".to_string(),
                    },
                })
                .collect();
            out.push(JClause {
                body,
                head: c.head.clone(),
            });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// id registries (first-seen order)
// ---------------------------------------------------------------------------
struct Ids {
    con_names: Vec<String>,
    con_id: HashMap<String, usize>,
    rol_names: Vec<String>,
    rol_id: HashMap<String, usize>,
}
impl Ids {
    fn new() -> Ids {
        Ids {
            con_names: Vec::new(),
            con_id: HashMap::new(),
            rol_names: Vec::new(),
            rol_id: HashMap::new(),
        }
    }
    fn cid(&mut self, n: &str) -> usize {
        if let Some(&i) = self.con_id.get(n) {
            return i;
        }
        let i = self.con_names.len();
        self.con_names.push(n.to_string());
        self.con_id.insert(n.to_string(), i);
        i
    }
    fn rid(&mut self, n: &str) -> usize {
        if let Some(&i) = self.rol_id.get(n) {
            return i;
        }
        let i = self.rol_names.len();
        self.rol_names.push(n.to_string());
        self.rol_id.insert(n.to_string(), i);
        i
    }
}

fn mk_varmap() -> HashMap<String, usize> {
    let mut m = HashMap::new();
    m.insert("x".to_string(), 0);
    m
}
fn vnum(vm: &mut HashMap<String, usize>, name: &str) -> usize {
    if let Some(&v) = vm.get(name) {
        return v;
    }
    let nv = vm.values().copied().max().map(|m| m + 1).unwrap_or(0);
    vm.insert(name.to_string(), nv);
    nv
}

fn direct_projection_atom(
    atom: &JAtom,
    variable_names: &mut Vec<String>,
) -> Option<DirectProjectionAtom> {
    let mut note = |name: &str| {
        if !variable_names.iter().any(|candidate| candidate == name) {
            variable_names.push(name.to_string());
        }
    };
    match atom {
        JAtom::Concept {
            concept,
            term: JTerm::Var { name },
        } => {
            note(name);
            Some(DirectProjectionAtom::Con {
                concept: concept.clone(),
                node: name.clone(),
                neg: false,
            })
        }
        JAtom::Role {
            role,
            source: JTerm::Var { name: source },
            target: JTerm::Var { name: target },
        } => {
            note(source);
            note(target);
            Some(DirectProjectionAtom::Rol {
                role: role.clone(),
                source: source.clone(),
                target: target.clone(),
            })
        }
        JAtom::Eq {
            left: JTerm::Var { name: left },
            right: JTerm::Var { name: right },
        } => {
            note(left);
            note(right);
            Some(DirectProjectionAtom::Equal {
                left: left.clone(),
                right: right.clone(),
            })
        }
        _ => None,
    }
}

fn direct_projection_clause(clause: &JClause) -> Option<DirectProjectionClause> {
    // `mk_varmap` reserves x=0 even when x first occurs after another variable.
    let mut variable_names = vec!["x".to_string()];
    let body = clause
        .body
        .iter()
        .map(|atom| direct_projection_atom(atom, &mut variable_names))
        .collect::<Option<Vec<_>>>()?;
    // The production converter erases owl:Nothing from a clause head. That is
    // semantically sound, but it is not the direct syntactic projection proved
    // by this certificate.
    if clause
        .head
        .iter()
        .any(|atom| matches!(atom, JAtom::Concept { concept, .. } if is_bottom(concept)))
    {
        return None;
    }
    let head = clause
        .head
        .iter()
        .map(|atom| direct_projection_atom(atom, &mut variable_names))
        .collect::<Option<Vec<_>>>()?;
    Some(DirectProjectionClause {
        variable_names,
        body,
        head,
    })
}

#[derive(Clone)]
struct MixedPairRecord {
    body: Vec<JAtom>,
    role: Option<String>,
    filler: Option<String>,
    role_count: usize,
    filler_count: usize,
    ok: bool,
}

fn mixed_projection_source(clauses: &[JClause]) -> Option<MixedProjectionSource> {
    let mut direct = Vec::new();
    let mut functions = Vec::new();
    let mut records: HashMap<String, MixedPairRecord> = HashMap::new();

    for clause in clauses {
        if let Some(projected) = direct_projection_clause(clause) {
            direct.push(projected);
            continue;
        }
        if clause.body.iter().any(atom_has_fun) || clause.head.len() != 1 {
            return None;
        }
        let (function, kind) = match &clause.head[0] {
            JAtom::Role {
                role,
                source: JTerm::Var { name: source },
                target: JTerm::Fun { function, arg },
            } if source == "x" && matches!(arg.as_ref(), JTerm::Var { name } if name == "x") => {
                (function.clone(), (Some(role.clone()), None))
            }
            JAtom::Concept {
                concept,
                term: JTerm::Fun { function, arg },
            } if !is_bottom(concept)
                && matches!(arg.as_ref(), JTerm::Var { name } if name == "x") =>
            {
                (function.clone(), (None, Some(concept.clone())))
            }
            _ => return None,
        };
        if !records.contains_key(&function) {
            functions.push(function.clone());
            records.insert(
                function.clone(),
                MixedPairRecord {
                    body: clause.body.clone(),
                    role: None,
                    filler: None,
                    role_count: 0,
                    filler_count: 0,
                    ok: true,
                },
            );
        }
        let record = records.get_mut(&function).unwrap();
        if record.body != clause.body {
            record.ok = false;
        }
        if let Some(role) = kind.0 {
            record.role_count += 1;
            if record
                .role
                .as_ref()
                .is_some_and(|existing| existing != &role)
            {
                record.ok = false;
            }
            record.role = Some(role);
        }
        if let Some(filler) = kind.1 {
            record.filler_count += 1;
            if record
                .filler
                .as_ref()
                .is_some_and(|existing| existing != &filler)
            {
                record.ok = false;
            }
            record.filler = Some(filler);
        }
    }

    let mut pairs = Vec::with_capacity(functions.len());
    for function in &functions {
        let record = records.get(function)?;
        if !record.ok || record.role_count != 1 || record.filler_count != 1 {
            return None;
        }
        // `mk_varmap` reserves x=0, and the emitted existential uses node 0.
        let mut variable_names = vec!["x".to_string()];
        let body = record
            .body
            .iter()
            .map(|atom| direct_projection_atom(atom, &mut variable_names))
            .collect::<Option<Vec<_>>>()?;
        pairs.push(SkolemProjectionPair {
            variable_names,
            body,
            source: "x".to_string(),
            function: function.clone(),
            role: record.role.clone()?,
            filler: record.filler.clone()?,
            neg: false,
        });
    }
    Some(MixedProjectionSource {
        functions,
        direct,
        pairs,
    })
}

fn bundle_projection_source(clauses: &[JClause]) -> Option<BundleProjectionSource> {
    let mut direct = Vec::new();
    let mut functions = Vec::new();
    let mut records: HashMap<String, ExjRec> = HashMap::new();
    let mut source_concepts = Vec::new();
    let mut source_concept_seen: HashSet<String> = HashSet::new();

    let mut note_concept = |concept: &str| {
        // Preserve the checker-facing first-seen order without the quadratic
        // linear search that made conversion dominate large production TBoxes
        // (ORE4604 has more than 80k distinct concepts and hundreds of
        // thousands of occurrences). This changes only evidence construction:
        // the emitted list is byte-for-byte the same stable deduplication.
        if source_concept_seen.insert(concept.to_string()) {
            source_concepts.push(concept.to_string());
        }
    };
    for clause in clauses {
        for atom in clause.body.iter().chain(&clause.head) {
            if let JAtom::Concept { concept, .. } = atom {
                if is_bottom(concept) {
                    return None;
                }
                note_concept(concept);
            }
        }
    }

    for clause in clauses {
        if let Some(projected) = direct_projection_clause(clause) {
            direct.push(projected);
            continue;
        }
        if clause.body.iter().any(atom_has_fun) || clause.head.len() != 1 {
            return None;
        }
        let (function, role, filler) = match &clause.head[0] {
            JAtom::Role {
                role,
                source: JTerm::Var { name: source },
                target: JTerm::Fun { function, arg },
            } if source == "x" && matches!(arg.as_ref(), JTerm::Var { name } if name == "x") => {
                (function.clone(), Some(role.clone()), None)
            }
            JAtom::Concept {
                concept,
                term: JTerm::Fun { function, arg },
            } if !is_bottom(concept)
                && matches!(arg.as_ref(), JTerm::Var { name } if name == "x") =>
            {
                (function.clone(), None, Some(concept.clone()))
            }
            _ => return None,
        };
        if !records.contains_key(&function) {
            functions.push(function.clone());
            records.insert(
                function.clone(),
                ExjRec {
                    body: clause.body.clone(),
                    role: None,
                    fillers: Vec::new(),
                    ok: true,
                },
            );
        }
        let record = records.get_mut(&function)?;
        if record.body != clause.body {
            record.ok = false;
        }
        if let Some(role) = role {
            if record.role.is_some() {
                record.ok = false;
            }
            record.role = Some(role);
        }
        if let Some(filler) = filler {
            record.fillers.push(filler);
        }
    }

    let mut bundles = Vec::with_capacity(functions.len());
    for function in &functions {
        let record = records.get(function)?;
        if !record.ok || record.role.is_none() || record.fillers.len() < 2 {
            return None;
        }
        let mut variable_names = vec!["x".to_string()];
        let body = record
            .body
            .iter()
            .map(|atom| direct_projection_atom(atom, &mut variable_names))
            .collect::<Option<Vec<_>>>()?;
        bundles.push(SkolemProjectionBundle {
            variable_names,
            body,
            source: "x".to_string(),
            function: function.clone(),
            role: record.role.clone()?,
            fillers: record
                .fillers
                .iter()
                .map(|concept| BundleProjectionLit {
                    concept: concept.clone(),
                    neg: false,
                })
                .collect(),
            definer: format!("def_exfil_{function}"),
        });
    }
    if bundles.is_empty() {
        return None;
    }
    Some(BundleProjectionSource {
        source_concepts,
        functions,
        direct,
        bundles,
        domain_extras: Vec::new(),
    })
}

#[cfg(test)]
mod direct_projection_tests {
    use super::*;

    fn var(name: &str) -> JTerm {
        JTerm::Var { name: name.into() }
    }

    fn app(function: &str, argument: &str) -> JTerm {
        JTerm::Fun {
            function: function.into(),
            arg: Box::new(var(argument)),
        }
    }

    fn skolem_pair(role_body: &str, filler_body: &str, argument: &str) -> Vec<JClause> {
        vec![
            JClause {
                body: vec![JAtom::Concept {
                    concept: role_body.into(),
                    term: var("x"),
                }],
                head: vec![JAtom::Role {
                    role: "r".into(),
                    source: var("x"),
                    target: app("f", argument),
                }],
            },
            JClause {
                body: vec![JAtom::Concept {
                    concept: filler_body.into(),
                    term: var("x"),
                }],
                head: vec![JAtom::Concept {
                    concept: "C".into(),
                    term: app("f", argument),
                }],
            },
        ]
    }

    fn disjunctive_skolem_filler() -> Vec<JClause> {
        let mut clauses = skolem_pair("A", "A", "x");
        clauses[1].head.push(JAtom::Concept {
            concept: "D".into(),
            term: app("f", "x"),
        });
        clauses
    }

    fn skolem_bundle() -> Vec<JClause> {
        let mut clauses = skolem_pair("A", "A", "x");
        clauses.push(JClause {
            body: vec![JAtom::Concept {
                concept: "A".into(),
                term: var("x"),
            }],
            head: vec![JAtom::Concept {
                concept: "D".into(),
                term: app("f", "x"),
            }],
        });
        clauses
    }

    fn convert_test_clauses(clauses: &[JClause]) -> TInput {
        convert(
            clauses,
            None,
            &std::collections::HashSet::new(),
            &[],
            &[],
            &[],
            false,
            &[],
            false,
        )
    }

    #[test]
    fn direct_projection_preserves_complete_function_free_source_order() {
        let _test_env = crate::test_env::write();
        let clause = JClause {
            body: vec![
                JAtom::Role {
                    role: "r".into(),
                    source: JTerm::Var { name: "y".into() },
                    target: JTerm::Var { name: "x".into() },
                },
                JAtom::Concept {
                    concept: "A".into(),
                    term: JTerm::Var { name: "z".into() },
                },
            ],
            head: vec![JAtom::Eq {
                left: JTerm::Var { name: "z".into() },
                right: JTerm::Var { name: "y".into() },
            }],
        };
        let projected = direct_projection_clause(&clause).expect("direct clause");
        assert_eq!(projected.variable_names, ["x", "y", "z"]);
        assert_eq!(projected.body.len(), 2);
        assert_eq!(projected.head.len(), 1);
    }

    #[test]
    fn direct_projection_defers_on_unproved_transformations() {
        let _test_env = crate::test_env::write();
        let function_clause = JClause {
            body: Vec::new(),
            head: vec![JAtom::Concept {
                concept: "A".into(),
                term: JTerm::Fun {
                    function: "f".into(),
                    arg: Box::new(JTerm::Var { name: "x".into() }),
                },
            }],
        };
        assert!(direct_projection_clause(&function_clause).is_none());

        let bottom_clause = JClause {
            body: Vec::new(),
            head: vec![JAtom::Concept {
                concept: "http://www.w3.org/2002/07/owl#Nothing".into(),
                term: JTerm::Var { name: "x".into() },
            }],
        };
        assert!(direct_projection_clause(&bottom_clause).is_none());
    }

    #[test]
    fn converter_carries_the_complete_direct_source_list() {
        let _test_env = crate::test_env::write();
        let clauses = vec![JClause {
            body: vec![JAtom::Concept {
                concept: "A".into(),
                term: JTerm::Var { name: "x".into() },
            }],
            head: vec![JAtom::Concept {
                concept: "B".into(),
                term: JTerm::Var { name: "x".into() },
            }],
        }];
        let named = std::collections::HashSet::from(["A".to_string(), "B".to_string()]);
        let converted = convert(&clauses, None, &named, &[], &[], &[], false, &[], false);
        assert_eq!(converted.dropped, 0);
        assert_eq!(converted.clauses.len(), 1);
        assert_eq!(converted.direct_projection_source.unwrap().len(), 1);
    }

    #[test]
    fn skolem_projection_requires_the_exact_proved_common_body() {
        let _test_env = crate::test_env::write();
        let valid = convert_test_clauses(&skolem_pair("A", "A", "x"));
        assert_eq!(valid.dropped, 0);
        assert!(valid.mixed_projection_source.is_some());
        assert!(valid.clauses.iter().any(|clause| {
            clause
                .head
                .iter()
                .any(|atom| matches!(atom, HAtom::Exist { .. }))
        }));

        let mismatched = convert_test_clauses(&skolem_pair("A", "B", "x"));
        assert_eq!(mismatched.dropped, 1);
        assert!(mismatched.mixed_projection_source.is_none());
        assert!(!mismatched.clauses.iter().any(|clause| {
            clause
                .head
                .iter()
                .any(|atom| matches!(atom, HAtom::Exist { .. }))
        }));
    }

    #[test]
    fn skolem_projection_requires_the_source_variable_as_function_argument() {
        let _test_env = crate::test_env::write();
        let converted = convert_test_clauses(&skolem_pair("A", "A", "y"));
        assert_eq!(converted.dropped, 2);
        assert!(converted.mixed_projection_source.is_none());
        assert!(!converted.clauses.iter().any(|clause| {
            clause
                .head
                .iter()
                .any(|atom| matches!(atom, HAtom::Exist { .. }))
        }));
    }

    #[test]
    fn skolem_projection_never_turns_a_disjunctive_head_into_conjunctive_fillers() {
        let _test_env = crate::test_env::write();
        let converted = convert_test_clauses(&disjunctive_skolem_filler());
        assert_eq!(converted.dropped, 1);
        assert!(converted.mixed_projection_source.is_none());
        assert!(!converted.clauses.iter().any(|clause| {
            clause
                .head
                .iter()
                .any(|atom| matches!(atom, HAtom::Exist { .. }))
        }));
    }

    #[test]
    fn converter_carries_exact_multi_filler_bundle_evidence() {
        let _test_env = crate::test_env::write();
        let converted = convert_test_clauses(&skolem_bundle());
        assert_eq!(converted.dropped, 0);
        assert!(converted.mixed_projection_source.is_none());
        let source = converted
            .bundle_projection_source
            .expect("multi-filler bundle evidence");
        assert_eq!(source.source_concepts, ["A", "C", "D"]);
        assert_eq!(source.functions, ["f"]);
        assert_eq!(source.bundles.len(), 1);
        assert_eq!(source.bundles[0].definer, "def_exfil_f");
        assert_eq!(source.bundles[0].fillers.len(), 2);
        assert!(converted.clauses.iter().any(|clause| {
            clause
                .head
                .iter()
                .any(|atom| matches!(atom, HAtom::Exist { .. }))
        }));
    }
}

struct ExjRec {
    body: Vec<JAtom>,
    role: Option<String>,
    fillers: Vec<String>,
    ok: bool,
}

/// insertion-ordered multimap (role name -> concept list), mirroring Python dict
struct OrderedMM {
    keys: Vec<String>,
    vals: HashMap<String, Vec<String>>,
}
impl OrderedMM {
    fn new() -> OrderedMM {
        OrderedMM {
            keys: Vec::new(),
            vals: HashMap::new(),
        }
    }
    fn push(&mut self, k: &str, v: &str) {
        if !self.vals.contains_key(k) {
            self.keys.push(k.to_string());
            self.vals.insert(k.to_string(), Vec::new());
        }
        self.vals.get_mut(k).unwrap().push(v.to_string());
    }
    fn get(&self, k: &str) -> &[String] {
        self.vals.get(k).map(|v| v.as_slice()).unwrap_or(&[])
    }
    fn iter(&self) -> impl Iterator<Item = (&String, &Vec<String>)> {
        self.keys
            .iter()
            .map(move |k| (k, self.vals.get(k).unwrap()))
    }
}

// ---------------------------------------------------------------------------
// convert
// ---------------------------------------------------------------------------
/// Validate a symbolic cardinality handoff before a native worker consumes it.
/// This checks conversion coverage, not Lean certification or source parsing.
pub fn validate_symbolic_cardinality_handoff(
    input: &TInput,
    source_bounds: &[crate::json_io::CardMeta],
) -> Result<(), String> {
    if input.dropped != 0 || !input.fenced.is_empty() {
        return Err(format!("symbolic handoff has {} dropped clauses and {} fenced constructs",
            input.dropped, input.fenced.len()));
    }
    if source_bounds.is_empty() || input.card_defs.len() != source_bounds.len() || !input.number {
        return Err("symbolic handoff lacks complete native cardinality definitions".into());
    }
    let expected: std::collections::HashSet<_> = source_bounds.iter().map(|bound|
        (bound.marker.as_str(), bound.min, bound.n, bound.role.as_str(), bound.filler.as_str())).collect();
    if expected.len() != source_bounds.len() {
        return Err("symbolic handoff contains duplicate source bounds".into());
    }
    let mut actual = std::collections::HashSet::new();
    for bound in &input.card_defs {
        let (Some(marker), Some(role), Some(filler)) = (
            input.concepts.get(bound.marker), input.roles.get(bound.role), input.concepts.get(bound.filler),
        ) else { return Err("symbolic handoff has an invalid cardinality index".into()); };
        if !actual.insert((marker.as_str(), bound.min, bound.n, role.as_str(), filler.as_str())) {
            return Err("symbolic handoff contains duplicate native bounds".into());
        }
    }
    if actual != expected {
        return Err("symbolic handoff changed a cardinality marker, role, filler, kind or bound".into());
    }
    Ok(())
}

/// Checked conversion for symbolic normalization; certified publication must
/// still validate the source and execution evidence independently.
impl TInput {
    /// True when the native bridge has the complete normalized source TBox
    /// (either via an explicit frontend completeness flag or non-empty
    /// `source_axioms` in legacy fixtures). Never infer completeness on an
    /// empty `source_axioms` vector without `source_axioms_complete`.
    pub fn has_complete_source_axioms(&self) -> bool {
        self.source_axioms_complete || !self.source_axioms.is_empty()
    }
}

pub fn convert_symbolic_cardinality(
    clauses: &[JClause],
    rbox: Option<&[Vec<String>]>,
    named: &std::collections::HashSet<String>,
    hooks: &crate::frontend::normalise::GroundHooks,
    abox: &crate::json_io::NominalAboxMeta,
    rules: &[JRule],
    ht_rules: bool,
) -> Result<TInput, String> {
    if !hooks.native_cardinalities_match_provenance() {
        return Err("symbolic conversion lacks valid cardinality provenance".into());
    }
    let mut input = convert(clauses, rbox, named, &hooks.cardinalities,
        &hooks.definers, &hooks.source_axioms, true, rules, ht_rules);
    if !install_nominal_abox(&mut input, abox) {
        return Err("symbolic conversion could not install the complete typed ABox".into());
    }
    validate_symbolic_cardinality_handoff(&input, &hooks.cardinalities)?;
    Ok(input)
}

/// Source-mode bridge handoff: bounds are reconstructed from the retained
/// source/definer DAG, rather than the fast worker's `card_defs` vector.
/// This verifies payload preservation only; bridge admission and certified
/// publication must independently check datatype and execution semantics.
fn source_axiom_names(source_axioms: &[crate::json_io::SourceAxiomMeta]) -> (
    std::collections::BTreeSet<String>, std::collections::BTreeSet<String>,
) {
    use crate::frontend::syntax::{Concept as C, Role as R};
    let mut concepts = std::collections::BTreeSet::new();
    let mut roles = std::collections::BTreeSet::new();
    let mut pending = Vec::new();
    for axiom in source_axioms {
        pending.extend([&axiom.left, &axiom.right]);
    }
    while let Some(concept) = pending.pop() {
        let role = match concept {
            C::Name(name) => { concepts.insert(name.clone()); None },
            C::Not(child) => { pending.push(child); None },
            C::And(children) | C::Or(children) => { pending.extend(children); None },
            C::Exists(role, child) | C::Forall(role, child)
            | C::AtLeast(_, role, child) | C::AtMost(_, role, child) => {
                pending.push(child); Some(role)
            },
            C::HasSelf(role) => Some(role),
            C::Top | C::Bottom | C::Nominal(_) => None,
        };
        if let Some(R::Name(name) | R::Inverse(name)) = role { roles.insert(name.clone()); }
    }
    (concepts, roles)
}

fn symbolic_source_names(hooks: &crate::frontend::normalise::GroundHooks) -> (
    std::collections::BTreeSet<String>, std::collections::BTreeSet<String>,
) {
    let (mut concepts, mut roles) = source_axiom_names(&hooks.source_axioms);
    for definition in &hooks.definers {
        concepts.insert(definition.marker.clone());
        concepts.extend(definition.operands.iter().cloned());
        if let Some(role) = &definition.role { roles.insert(role.clone()); }
    }
    (concepts, roles)
}

pub fn validate_symbolic_source_handoff(
    input: &TInput,
    hooks: &crate::frontend::normalise::GroundHooks,
) -> Result<(), String> {
    if !hooks.native_cardinalities_match_provenance() {
        return Err("symbolic source handoff lacks valid bound provenance".into());
    }
    if input.dropped != 0 {
        return Err("symbolic source handoff dropped source clauses".into());
    }
    if hooks.source_axioms.is_empty() || input.source_axioms != hooks.source_axioms
        || input.definers != hooks.definers
    {
        return Err("symbolic source handoff changed source axioms or definer evidence".into());
    }
    let (concepts, roles) = symbolic_source_names(hooks);
    let present_concepts: std::collections::HashSet<_> = input.concepts.iter().collect();
    let present_roles: std::collections::HashSet<_> = input.roles.iter().collect();
    if present_concepts.len() != input.concepts.len() || present_roles.len() != input.roles.len()
        || concepts.iter().any(|name| !present_concepts.contains(name))
        || roles.iter().any(|name| !present_roles.contains(name))
    {
        return Err("symbolic source handoff lost or duplicated a source symbol".into());
    }
    Ok(())
}

pub fn convert_symbolic_source(
    clauses: &[JClause],
    rbox: Option<&[Vec<String>]>,
    named: &std::collections::HashSet<String>,
    hooks: &crate::frontend::normalise::GroundHooks,
    abox: &crate::json_io::NominalAboxMeta,
) -> Result<TInput, String> {
    if !hooks.native_cardinalities_match_provenance() {
        return Err("symbolic source conversion lacks valid bound provenance".into());
    }
    let mut input = convert(clauses, rbox, named, &hooks.cardinalities,
        &hooks.definers, &hooks.source_axioms, false, &[], false);
    input.source_axioms_complete = hooks.source_axioms_complete || !hooks.source_axioms.is_empty();
    // Symbolic-only names need not occur in ordinary clauses. Preserve their
    // identity without changing any existing numeric index.
    let (concepts, roles) = symbolic_source_names(hooks);
    let mut present: std::collections::HashSet<_> = input.concepts.iter().cloned().collect();
    for concept in concepts {
        if present.insert(concept.clone()) { input.concepts.push(concept); }
    }
    let mut present: std::collections::HashSet<_> = input.roles.iter().cloned().collect();
    for role in roles {
        if present.insert(role.clone()) { input.roles.push(role); }
    }
    let mut queried: std::collections::HashSet<_> = input.queries.iter().copied().collect();
    for (index, concept) in input.concepts.iter().enumerate() {
        if named.contains(concept) && queried.insert(index) { input.queries.push(index); }
    }
    if !install_nominal_abox(&mut input, abox) {
        return Err("symbolic source conversion could not install typed ABox".into());
    }
    validate_symbolic_source_handoff(&input, hooks)?;
    Ok(input)
}

pub fn convert(
    clauses: &[JClause],
    rbox: Option<&[Vec<String>]>,
    named: &std::collections::HashSet<String>,
    cardinalities: &[crate::json_io::CardMeta],
    definers: &[crate::json_io::DefinerMeta],
    source_axioms: &[crate::json_io::SourceAxiomMeta],
    card_enabled: bool,
    rules: &[JRule],
    ht_rules: bool,
) -> TInput {
    convert_with_rule_abox(
        clauses, rbox, named, cardinalities, definers, source_axioms, card_enabled, rules,
        ht_rules, false, &[],
    )
}

/// [`convert`] with an explicit list of KM-synthesized individual short names
/// introduced in this run (never bound to `__O__` for DL-safe rules).
pub fn convert_with_synthetic_individuals(
    clauses: &[JClause],
    rbox: Option<&[Vec<String>]>,
    named: &std::collections::HashSet<String>,
    cardinalities: &[crate::json_io::CardMeta],
    definers: &[crate::json_io::DefinerMeta],
    source_axioms: &[crate::json_io::SourceAxiomMeta],
    card_enabled: bool,
    rules: &[JRule],
    ht_rules: bool,
    synthetic_individuals: &[String],
) -> TInput {
    convert_with_rule_abox(
        clauses, rbox, named, cardinalities, definers, source_axioms, card_enabled, rules,
        ht_rules, false, synthetic_individuals,
    )
}

/// Preserve the named graph for original-source rule-model verification even
/// when finite grounding leaves no executable rules. Ordinary conversion keeps
/// its historical rule-free behavior; this entry does not authorize publication.
pub fn convert_rule_model(
    clauses: &[JClause], named: &std::collections::HashSet<String>,
    cardinalities: &[crate::json_io::CardMeta], definers: &[crate::json_io::DefinerMeta],
    source_axioms: &[crate::json_io::SourceAxiomMeta], rules: &[JRule],
) -> TInput {
    convert_with_rule_abox(
        clauses, None, named, cardinalities, definers, source_axioms, false, rules, true, true, &[],
    )
}

/// [`convert_rule_model`] with explicit tracked synthetic individual short names.
pub fn convert_rule_model_with_synthetic_individuals(
    clauses: &[JClause], named: &std::collections::HashSet<String>,
    cardinalities: &[crate::json_io::CardMeta], definers: &[crate::json_io::DefinerMeta],
    source_axioms: &[crate::json_io::SourceAxiomMeta], rules: &[JRule],
    synthetic_individuals: &[String],
) -> TInput {
    convert_with_rule_abox(
        clauses, None, named, cardinalities, definers, source_axioms, false, rules, true, true,
        synthetic_individuals,
    )
}

fn clause_has_forall_marker(c: &JClause) -> bool {
    c.body.iter().chain(c.head.iter()).any(|a| {
        matches!(a, crate::json_io::JAtom::Concept { concept, .. } if concept.starts_with("__forall__"))
    })
}

#[allow(clippy::too_many_arguments)]
fn convert_with_rule_abox(
    clauses: &[JClause],
    rbox: Option<&[Vec<String>]>,
    named: &std::collections::HashSet<String>,
    cardinalities: &[crate::json_io::CardMeta],
    definers: &[crate::json_io::DefinerMeta],
    source_axioms: &[crate::json_io::SourceAxiomMeta],
    card_enabled: bool,
    rules: &[JRule],
    ht_rules: bool,
    retain_rule_abox: bool,
    synthetic_individuals: &[String],
) -> TInput {
    // The frontend's `__forall__` markers encode universals over transitive
    // roles for the CB engine (`preprocess::forall_transitivity_clauses`).
    // The HT side reads transitivity from the RBox itself, and the markers are
    // a conservative extension, so they are left out of its input.
    let without_forall_markers: Vec<JClause>;
    let clauses: &[JClause] = if clauses.iter().any(clause_has_forall_marker) {
        without_forall_markers = clauses.iter().filter(|c| !clause_has_forall_marker(c)).cloned().collect();
        &without_forall_markers
    } else {
        clauses
    };
    let mut ids = Ids::new();
    let mut dropped: usize = 0;
    let mut ht: Vec<HtClause> = Vec::new();
    // Source-projection documents are runtime proof payloads, not reasoning
    // input. Building them duplicates the complete source clause set and, on
    // large production TBoxes, materially raises both conversion time and peak
    // RSS. Keep them in unit tests (which exercise the producer) and whenever a
    // proof-carrying HT publication was explicitly requested. Ordinary
    // classification retains exactly the same executable TInput without this
    // dead metadata.
    let projection_evidence = cfg!(test) || crate::tableau::ht_lean_certification_requested();
    let mut direct_projection_source = projection_evidence
        .then(|| {
            clauses
                .iter()
                .map(direct_projection_clause)
                .collect::<Option<Vec<_>>>()
        })
        .flatten();
    let mixed_projection_source = projection_evidence
        .then(|| mixed_projection_source(clauses))
        .flatten();
    let mut bundle_projection_source = projection_evidence
        .then(|| bundle_projection_source(clauses))
        .flatten();
    // KM_HT_RULES: ground ABox facts intercepted in pass 1 (so they are not
    // dropped as un-clausifiable ground clauses), seeded as nominal nodes below.
    let mut abox_facts: Vec<AboxFact> = Vec::new();

    // The rule machinery (ABox-as-nominal seeding + DL-safe rule firing + the
    // emelim suppression that keeps the rule's complementary markers intact) is
    // active ONLY when the ontology actually carries DL-safe rules. Gating on
    // `!rules.is_empty()` (not on `ht_rules` alone) makes `ht_rules` INERT on
    // every rule-free ontology: no ABox reseeding, and emelim still runs exactly
    // as before. So `ht_rules` can default-on with zero blast radius outside the
    // SWRL onts (2669/15516), where firing the rules is strictly more correct
    // (they are DL-safe Horn — sound — and reveal a real inconsistency the gold
    // reasoner misses; HermiT agrees. See docs/CONTESTED-GOLD.md).
    // Source-model verification is the explicit exception: finite grounding
    // may remove every rule while the original named graph is still required.
    let rules_active = retain_rule_abox || (ht_rules && !rules.is_empty());

    // KM_HT_CARD: the frontend tagged each `≥n`/`≤n` restriction with a `CardMeta`.
    // Install the Konclude first-class number rule (built below into `card_defs`)
    // and DROP exactly the clausal pigeonhole the frontend emitted for those
    // markers, so each restriction reaches the HT via a single representation.
    // Only do the card transform when the ont is in the card-ROUTABLE fragment
    // (the same guard `race::spawn_ht`'s `card_candidate` uses): no datatype (no
    // concrete-domain oracle in the Ht). Nominals ARE allowed — the fast Ht carries
    // the SHOQ o-rule (`process_nominals`, which merges through the same `merge_into`
    // as the ≤n rule, i.e. Konclude `mergeIndividual`), so SHOQ number onts fold
    // correctly with the first-class card rules (ore_ont_9540: 66/66 gold-exact,
    // 46252→64 nodes). Datatype onts still keep the clausal `⋁ Eq` pigeonhole and
    // route elsewhere (QO / shoq / CB) — dropping it + emitting `card_defs` the other
    // routes cannot consume would lose the cardinality (or panic the QO apply_head).
    let card_routable = !clauses.iter().any(|c| {
        c.body.iter().chain(c.head.iter()).any(|a| {
            matches!(a, JAtom::Concept { concept, .. }
                if concept.starts_with("__dt__"))
        })
    });
    // The card transform must fire ONLY when the ont will actually take the card
    // route. Inverse-free inputs use the established SHOQ path. A named-RBox
    // inverse input is admitted only after the normalized role-separation check
    // below proves that no number role is inverse-connected or non-simple; all
    // inverse clauses remain present and the worker uses inverse-aware blocking.
    // Every other inverse+number input keeps its clausal pigeonhole and emits no
    // `card_defs`, so QO/CB cannot silently lose the cardinality.
    let has_inverse_rbox = rbox
        .map(|rb| {
            rb.iter()
                .any(|ax| ax.first().map(String::as_str) == Some("inverse"))
        })
        .unwrap_or(false);
    // Inverse roles used INSIDE a concept expression (`ObjectInverseOf` in
    // `∃R⁻.C` / `∀R⁻.C` / `≥n R⁻.C` / `≤n R⁻.C`, or `SubObjectPropertyOf(_, R⁻)`)
    // NEVER surface as an RBox `inverse` axiom: the frontend clausifies them into
    // `__inv__R` bridge clauses (`normalise.rs::link_inverse`, the sole producer
    // of `__inv__` role names), which stay in the ordinary clause set. So
    // `has_inverse_rbox` above is blind to them, and a number restriction over
    // such a role would look inverse-free here. That is unsound: `card_active`
    // would drop the clausal `⋁ Eq` pigeonhole and emit first-class `card_defs`,
    // yet `inverse_pairs` stays empty (so `tin.inverse=false`) and the ont would
    // reach the INVERSE-BLIND fast-Ht card/ALCQ arm, which has no double blocking
    // (SHIQ needs inverse-aware blocking). Detect the `__inv__` roles and fold
    // them into the inverse signal so the card transform fails closed (keeps the
    // pigeonhole, emits no `card_defs` → CB/QO handles it) and the
    // `inverse+number(SHIQ)` fence below arms. Precise + fail-closed: `__inv__`
    // is frontend-internal, so a genuine inverse-free cardinality ont (the
    // validated 9540/7499 SHOQ/SHQ number route) is untouched.
    let has_concept_inverse = clauses.iter().any(|c| {
        c.body
            .iter()
            .chain(c.head.iter())
            .any(|a| matches!(a, JAtom::Role { role, .. } if role.starts_with("__inv__")))
    });
    let has_inverse = has_inverse_rbox || has_concept_inverse;
    let inverse_cardinality_role_separable = has_inverse_rbox
        && !has_concept_inverse
        && normalized_inverse_cardinality_role_separable(clauses, rbox, cardinalities);
    let card_active = !cardinalities.is_empty()
        && card_enabled
        && card_routable
        && (!has_inverse || inverse_cardinality_role_separable);
    let mut min_markers: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut max_markers: std::collections::HashSet<String> = std::collections::HashSet::new();
    if card_active && projection_evidence {
        for cm in cardinalities {
            if cm.min {
                min_markers.insert(cm.marker.clone());
            } else {
                max_markers.insert(cm.marker.clone());
            }
        }
    }

    // KM_HT_CARD_DROP_EM: read once (not per-clause); inert unless card is active.
    // KM_HT_CARD_RECOG also drops the clausal `⊤→Q∨NQ` excluded middle — the
    // deterministic propagation recognition (`card_recog_step` in the HT) replaces
    // it, so the per-node branch must not remain.
    let drop_em = card_active
        && (std::env::var_os("KM_HT_CARD_DROP_EM").is_some()
            || std::env::var_os("KM_NO_HT_CARD_RECOG").is_none());
    let mut exact_cardinality_marker_names = std::collections::HashSet::new();
    let mut exact_cardinality_marker_pairs: Vec<(String, String)> = Vec::new();
    if drop_em {
        for clause in clauses {
            if em_recognition_drop(clause, &min_markers, &max_markers) {
                let markers: Vec<&str> = clause
                    .head
                    .iter()
                    .filter_map(|atom| match atom {
                        JAtom::Concept { concept, .. }
                            if min_markers.contains(concept) || max_markers.contains(concept) =>
                        {
                            Some(concept.as_str())
                        }
                        _ => None,
                    })
                    .collect();
                if markers.len() != 2 || clause.head.len() != 2 {
                    continue;
                }
                let Some(left) = cardinalities.iter().find(|card| card.marker == markers[0]) else {
                    continue;
                };
                let Some(right) = cardinalities.iter().find(|card| card.marker == markers[1])
                else {
                    continue;
                };
                let complementary = left.min != right.min
                    && left.role == right.role
                    && left.filler == right.filler
                    && if left.min {
                        right.n.checked_add(1) == Some(left.n)
                    } else {
                        left.n.checked_add(1) == Some(right.n)
                    };
                if complementary {
                    exact_cardinality_marker_names.insert(markers[0].to_string());
                    exact_cardinality_marker_names.insert(markers[1].to_string());
                    let oriented = if left.min {
                        (markers[1].to_string(), markers[0].to_string())
                    } else {
                        (markers[0].to_string(), markers[1].to_string())
                    };
                    if !exact_cardinality_marker_pairs.contains(&oriented) {
                        exact_cardinality_marker_pairs.push(oriented);
                    }
                }
            }
        }
    }
    if card_active && projection_evidence {
        // The cardinality projection checker accounts for exactly the source
        // expansion clauses replaced by first-class definitions. Preserve the
        // complete residual source for the ordinary direct checker. If even one
        // residual clause needs another transformation, certification remains
        // unavailable rather than silently omitting it.
        direct_projection_source = clauses
            .iter()
            .filter(|clause| {
                !card_drop(clause, cardinalities)
                    && !(drop_em && em_recognition_drop(clause, &min_markers, &max_markers))
            })
            .map(direct_projection_clause)
            .collect::<Option<Vec<_>>>();
    }

    // KM_HT_CARD_GUARD_EM: rewrite the `⊤ → Q ∨ NQ` recognition splits into
    // guarded form before pass 1 (the sound, lazy-unfolding form of DROP_EM).
    // Inert unless card is active and the flag is set.
    let guard_em = card_active && std::env::var_os("KM_HT_CARD_GUARD_EM").is_some();
    let guarded_storage: Vec<JClause>;
    let clauses: &[JClause] = if guard_em {
        guarded_storage = guard_em_transform(clauses, &min_markers, &max_markers);
        &guarded_storage
    } else {
        clauses
    };

    // exj as an insertion-ordered map: f -> ExjRec
    let mut exj_order: Vec<String> = Vec::new();
    let mut exj: HashMap<String, ExjRec> = HashMap::new();

    let mut passthrough: Vec<JClause> = Vec::new();
    let mut eq_clauses: Vec<JClause> = Vec::new();
    let mut distinct_pairs: Vec<(String, String)> = Vec::new();

    // ---- pass 1: collect existential-introduction clauses by function symbol ----
    // KM_KEEP_CHAIN_AXIOMS: detect role chains (R1∘R2⊑R) and transitive roles
    // (R∘R⊑R) from the raw axioms, store as side data (`chains`/`transitive`),
    // and EXCLUDE the raw axioms from the clause set.  Keeping them in the
    // clause set bloats cb_to_ht's cardinality/disjunction expansion (14817:
    // +33 7-body-3-eq clauses + 13 global disjunctions → QoSat cascade).  The
    // chain info is consumed by the Ht chain-unfolding (ht_chain_unfolding_
    // clauses) and the QoSat fprop chain-unfolding — the faithful Konclude
    // role-automaton port. Enabled for the trigger/bridge production route;
    // otherwise it remains explicitly opt-in.
    let keep_chains = std::env::var_os("KM_KEEP_CHAIN_AXIOMS").is_some()
        || std::env::var_os("KM_TRIGGER_ABSORB").is_some();
    let mut detected_chains: Vec<(usize, usize, usize)> = Vec::new();
    let mut detected_transitive: Vec<usize> = Vec::new();
    if keep_chains {
        for c in clauses {
            let body = &c.body;
            let head = &c.head;
            if body.len() != 2 || head.len() != 1 {
                continue;
            }
            // 2 role-body + 1 role-head
            let roles: Vec<(&str, &crate::json_io::JTerm, &crate::json_io::JTerm)> = body
                .iter()
                .filter_map(|a| match a {
                    crate::json_io::JAtom::Role {
                        role,
                        source,
                        target,
                    } => Some((role.as_str(), source, target)),
                    _ => None,
                })
                .collect();
            if roles.len() != 2 {
                continue;
            }
            if let crate::json_io::JAtom::Role {
                role: hr,
                source: hs,
                target: ht,
            } = &head[0]
            {
                let (r1n, r1s, r1t) = roles[0];
                let (r2n, r2s, r2t) = roles[1];
                // orient: first.target == second.source (middle)
                let (fr, fs, sr, st) = if r1t == r2s {
                    (r1n, r1s, r2n, r2t)
                } else if r2t == r1s {
                    (r2n, r2s, r1n, r1t)
                } else {
                    continue;
                };
                // head source = first.source, head target = second.target
                if hs == fs && ht == st && fs != st {
                    let r1id = ids.rid(fr);
                    let r2id = ids.rid(sr);
                    let hrid = ids.rid(hr);
                    if r1id == r2id && r2id == hrid {
                        // R∘R⊑R (transitive)
                        if !detected_transitive.contains(&hrid) {
                            detected_transitive.push(hrid);
                        }
                    } else {
                        detected_chains.push((r1id, r2id, hrid));
                    }
                }
            }
        }
    }
    for c in clauses {
        // KM_KEEP_CHAIN_AXIOMS: skip the raw chain/transitive axioms (detected
        // above as side data; keeping them in the clause set bloats cb_to_ht).
        if keep_chains
            && c.body.len() == 2
            && c.head.len() == 1
            && c.body
                .iter()
                .all(|a| matches!(a, crate::json_io::JAtom::Role { .. }))
            && matches!(c.head[0], crate::json_io::JAtom::Role { .. })
        {
            continue;
        }
        if rules_active {
            if let Some(f) = abox_fact(c) {
                abox_facts.push(f);
                continue;
            }
        }
        // KM_HT_CARD: drop the clausal cardinality expansion the frontend emitted
        // for a card marker (the `≥n` Skolem successors + distinctness, and the
        // `≤n` Eq-head). The first-class rule in `card_defs` replaces it.
        if card_active && card_drop(c, cardinalities) {
            continue;
        }
        // KM_HT_CARD_DROP_EM (experimental, gated): also drop the clausal
        // `⊤ → Q ∨ NQ` excluded-middle RECOGNITION clause for a card marker. This
        // clause fires in EVERY context (empty body) and forces every node to branch
        // on every cardinality definer — the source of the disjunction-search
        // non-convergence on qualified-cardinality onts (ore_ont_10019: 10 such
        // splits × ~330 nodes). The first-class `card_defs` ≥n/≤n rules already
        // enforce the cardinality on the nodes that carry the role; this experiment
        // measures whether dropping the global per-node recognition branch lets the
        // search converge (and how much recognition completeness it costs vs HermiT).
        if drop_em && em_recognition_drop(c, &min_markers, &max_markers) {
            continue;
        }
        let mut head_funs: Vec<String> = Vec::new();
        for a in &c.head {
            match a {
                JAtom::Concept { term, .. } => {
                    if let Some(f) = fun_sym(term) {
                        if !head_funs.iter().any(|x| x == f) {
                            head_funs.push(f.to_string());
                        }
                    }
                }
                JAtom::Role { source, target, .. } => {
                    for t in [source, target] {
                        if let Some(f) = fun_sym(t) {
                            if !head_funs.iter().any(|x| x == f) {
                                head_funs.push(f.to_string());
                            }
                        }
                    }
                }
                JAtom::Eq { .. } => {}
            }
        }
        if !head_funs.is_empty() {
            if c.body.iter().any(atom_has_fun) || head_funs.len() != 1 {
                if std::env::var_os("KM_HT_TRACE_DROPPED").is_some() { eprintln!("KM_HT_TRACE_DROPPED clause={}", serde_json::to_string(c).unwrap_or_default()); }
                dropped += 1;
                continue;
            }
            let f = head_funs.pop().unwrap();
            if !exj.contains_key(&f) {
                exj_order.push(f.clone());
                exj.insert(
                    f.clone(),
                    ExjRec {
                        body: c.body.clone(),
                        role: None,
                        fillers: Vec::new(),
                        ok: true,
                    },
                );
            } else if exj.get(&f).is_some_and(|record| record.body != c.body) {
                // One unary Skolem function denotes one witness selected from
                // its source value. Combining halves guarded by different
                // bodies can attach a filler that is not required whenever the
                // role half fires. The Lean projection theorem therefore
                // requires an exact common body.
                exj.get_mut(&f).unwrap().ok = false;
            }
            let rec = exj.get_mut(&f).unwrap();
            // Separate singleton filler clauses are conjunctive obligations,
            // but atoms within one DL-clause head are alternatives. Folding a
            // disjunctive Skolem head into `fillers` would strengthen `C ∨ D`
            // to `C ∧ D`, so such input must defer.
            if c.head.len() != 1 {
                rec.ok = false;
            }
            for a in &c.head {
                match a {
                    JAtom::Role {
                        role,
                        source,
                        target: JTerm::Fun { function, arg },
                    } if function == &f => {
                        let src_is_x = matches!(source, JTerm::Var { name } if name == "x");
                        let arg_is_x = matches!(arg.as_ref(), JTerm::Var { name } if name == "x");
                        if src_is_x && arg_is_x {
                            if rec.role.is_some() && rec.role.as_deref() != Some(role.as_str()) {
                                rec.ok = false;
                            }
                            rec.role = Some(role.clone());
                        } else {
                            rec.ok = false;
                        }
                    }
                    JAtom::Concept {
                        concept,
                        term: JTerm::Fun { function, arg },
                    } if function == &f => {
                        if matches!(arg.as_ref(), JTerm::Var { name } if name == "x") {
                            rec.fillers.push(concept.clone());
                        } else {
                            rec.ok = false;
                        }
                    }
                    _ => {
                        rec.ok = false;
                    }
                }
            }
            continue;
        }
        // ---- no head function symbols ----
        let body_eq_pairs: Vec<(String, String)> = c.body.iter().filter_map(eq_fun_pair).collect();
        if !body_eq_pairs.is_empty() && c.head.is_empty() {
            distinct_pairs.extend(body_eq_pairs);
        } else if c.body.iter().any(atom_has_fun) {
            if std::env::var_os("KM_HT_TRACE_DROPPED").is_some() { eprintln!("KM_HT_TRACE_DROPPED clause={}", serde_json::to_string(c).unwrap_or_default()); }
            dropped += 1;
        } else if c
            .head
            .iter()
            .chain(c.body.iter())
            .any(|a| matches!(a, JAtom::Eq { .. }))
        {
            eq_clauses.push(c.clone());
        } else {
            if !source_axioms.is_empty()
                && !crate::routing::ground_rule_zero_rules_mode()
                && matches!(
                    c.body.as_slice(),
                    [JAtom::Concept { concept, term: JTerm::Var { name: vx } }]
                        if concept == crate::frontend::sorts::DATA_SORT
                            && !c.head.is_empty()
                            && c.head.iter().all(|atom| matches!(
                                atom,
                                JAtom::Concept { concept: hc, term: JTerm::Var { name: hv } }
                                    if hc.starts_with("__dt__") && hv == vx
                            ))
                )
            {
                passthrough.push(JClause {
                    body: Vec::new(),
                    head: c.head.clone(),
                });
            } else {
                passthrough.push(c.clone());
            }
        }
    }

    let mut funcs_needing_slot: std::collections::HashSet<String> =
        std::collections::HashSet::new();
    for (fi, fj) in &distinct_pairs {
        funcs_needing_slot.insert(fi.clone());
        funcs_needing_slot.insert(fj.clone());
    }

    // ---- parse the RBox ----
    let mut fenced: Vec<Fenced> = Vec::new();
    let mut subrole_pairs: Vec<(String, String)> = Vec::new();
    let mut inverse_pairs: Vec<(String, String)> = Vec::new();
    let mut domains = OrderedMM::new();
    let mut ranges = OrderedMM::new();
    if let Some(rb) = rbox {
        for ax in rb {
            match ax.first().map(String::as_str) {
                Some("subrole") => subrole_pairs.push((ax[1].clone(), ax[2].clone())),
                Some("inverse") => inverse_pairs.push((ax[1].clone(), ax[2].clone())),
                Some("domain") => domains.push(&ax[1], &ax[2]),
                Some("range") => ranges.push(&ax[1], &ax[2]),
                Some("transitive") => {
                    let role = ids.rid(&ax[1]);
                    if !detected_transitive.contains(&role) {
                        detected_transitive.push(role);
                    }
                }
                Some("chain") => {
                    let chain = (ids.rid(&ax[1]), ids.rid(&ax[2]), ids.rid(&ax[3]));
                    if !detected_chains.contains(&chain) {
                        detected_chains.push(chain);
                    }
                }
                Some("chain-n") if !crate::routing::ground_rule_zero_rules_mode() => {
                    // `normalise.rs` decomposes n-ary chains into binary chain
                    // clauses `r_1 o r_2 -> __chain__k` that `extract_chains`
                    // already collected into `detected_chains` (when `keep_chains`
                    // is true). Multiple n-ary chains can share a suffix and
                    // therefore emit distinct intermediate roles for the same
                    // `(left, current)` pair, so track the full reachable
                    // frontier rather than committing greedily to the first match.
                    let covered = keep_chains && ax.len() >= 4 && {
                        let sup = ids.rid(&ax[1]);
                        let steps: Vec<usize> = ax[2..].iter().map(|r| ids.rid(r)).collect();
                        let mut frontier = vec![*steps.last().unwrap()];
                        for (idx, &left) in steps[..steps.len() - 1].iter().enumerate().rev() {
                            let mut next = Vec::new();
                            for &current in &frontier {
                                if idx == 0 {
                                    if detected_chains.contains(&(left, current, sup))
                                        && !next.contains(&sup)
                                    {
                                        next.push(sup);
                                    }
                                } else {
                                    for &(r1, r2, s) in &detected_chains {
                                        if r1 == left && r2 == current && !next.contains(&s) {
                                            next.push(s);
                                        }
                                    }
                                }
                            }
                            frontier = next;
                            if frontier.is_empty() {
                                break;
                            }
                        }
                        !frontier.is_empty()
                    };
                    if !covered {
                        fenced.push(Fenced {
                            reason: "unknown-rbox".into(),
                            detail: format!("{:?}", ax),
                        });
                    }
                }
                Some("fenced") if ax.get(1).map(String::as_str) == Some("symmetric-role") => {
                    // Konclude represents a symmetric role as its own inverse.
                    // The frontend's reverse-edge clause already carries the
                    // same semantics; retain it in the production RBox too so
                    // the bridge is not rejected merely by this metadata tag.
                    inverse_pairs.push((ax[2].clone(), ax[2].clone()));
                }
                Some("fenced") => fenced.push(Fenced {
                    reason: ax[1].clone(),
                    detail: ax[2].clone(),
                }),
                _ => fenced.push(Fenced {
                    reason: "unknown-rbox".into(),
                    detail: format!("{:?}", ax),
                }),
            }
        }
    }

    // The bundle certificate treats generated RBox clauses as source premises.
    // Preserve their exact two-variable clause forms so Lean can reconstruct
    // every inclusion path and final domain premise independently of Rust's
    // closure computation.
    if let Some(source) = bundle_projection_source.as_mut() {
        let mut source_concept_seen: HashSet<String> =
            source.source_concepts.iter().cloned().collect();
        for (sub, sup) in &subrole_pairs {
            source.direct.push(DirectProjectionClause {
                variable_names: vec!["x".to_string(), "y".to_string()],
                body: vec![DirectProjectionAtom::Rol {
                    role: sub.clone(),
                    source: "x".to_string(),
                    target: "y".to_string(),
                }],
                head: vec![DirectProjectionAtom::Rol {
                    role: sup.clone(),
                    source: "x".to_string(),
                    target: "y".to_string(),
                }],
            });
        }
        for (role, concepts) in domains.iter() {
            for concept in concepts {
                if source_concept_seen.insert(concept.clone()) {
                    source.source_concepts.push(concept.clone());
                }
                source.direct.push(DirectProjectionClause {
                    variable_names: vec!["x".to_string(), "y".to_string()],
                    body: vec![DirectProjectionAtom::Rol {
                        role: role.clone(),
                        source: "x".to_string(),
                        target: "y".to_string(),
                    }],
                    head: vec![DirectProjectionAtom::Con {
                        concept: concept.clone(),
                        node: "x".to_string(),
                        neg: false,
                    }],
                });
            }
        }
    }

    // Reflexive-transitive super-role closure together with one concrete path
    // for each reached role. Lean checks every edge of the selected path.
    let super_role_paths = |r: &str| -> Vec<(String, Vec<String>)> {
        let mut seen: Vec<(String, Vec<String>)> = vec![(r.to_string(), Vec::new())];
        let mut frontier: Vec<(String, Vec<String>)> = vec![(r.to_string(), Vec::new())];
        while let Some((cur, path)) = frontier.pop() {
            for (sub, sup) in &subrole_pairs {
                if *sub == cur && !seen.iter().any(|(role, _)| role == sup) {
                    let mut next_path = path.clone();
                    next_path.push(sup.clone());
                    seen.push((sup.clone(), next_path.clone()));
                    frontier.push((sup.clone(), next_path));
                }
            }
        }
        seen
    };

    // ---- emit existentials ----
    for f in &exj_order {
        let rec = &exj[f];
        if !rec.ok || rec.role.is_none() || rec.fillers.is_empty() {
            if std::env::var_os("KM_HT_TRACE_DROPPED").is_some() { eprintln!("KM_HT_TRACE_DROPPED existential={} ok={} role={:?} fillers={}", f, rec.ok, rec.role, rec.fillers.len()); }
            dropped += 1;
            continue;
        }
        let mut vm = mk_varmap();
        let mut bod: Vec<HAtom> = Vec::new();
        let mut bad = false;
        for a in &rec.body {
            match a {
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } => {
                    let v = vnum(&mut vm, name);
                    bod.push(HAtom::Concept {
                        neg: false,
                        c: ids.cid(concept),
                        t: v,
                    });
                }
                JAtom::Role {
                    role,
                    source: JTerm::Var { name: sn },
                    target: JTerm::Var { name: tn },
                } => {
                    let s = vnum(&mut vm, sn);
                    let t = vnum(&mut vm, tn);
                    bod.push(HAtom::Role {
                        r: ids.rid(role),
                        s,
                        t,
                    });
                }
                _ => bad = true,
            }
        }
        if bad {
            if std::env::var_os("KM_HT_TRACE_DROPPED").is_some() {
                eprintln!(
                    "KM_HT_TRACE_DROPPED existential={} body={}",
                    f,
                    serde_json::to_string(&rec.body).unwrap_or_default()
                );
            }
            dropped += 1;
            continue;
        }
        let mut fillers = rec.fillers.clone();
        if funcs_needing_slot.contains(f) {
            fillers.push(format!("__slot__{}", f));
        }
        let fil = if fillers.len() == 1 && !is_bottom(&fillers[0]) {
            ids.cid(&fillers[0])
        } else {
            let dname = format!("def_exfil_{}", f);
            let fil = ids.cid(&dname);
            for cn in &fillers {
                if is_bottom(cn) {
                    ht.push(HtClause {
                        body: vec![HAtom::Concept {
                            neg: false,
                            c: ids.cid(&dname),
                            t: 0,
                        }],
                        head: vec![],
                    });
                } else {
                    let cc = ids.cid(cn);
                    ht.push(HtClause {
                        body: vec![HAtom::Concept {
                            neg: false,
                            c: ids.cid(&dname),
                            t: 0,
                        }],
                        head: vec![HAtom::Concept {
                            neg: false,
                            c: cc,
                            t: 0,
                        }],
                    });
                }
            }
            fil
        };
        let role = rec.role.as_ref().unwrap();
        let rrole = ids.rid(role);
        ht.push(HtClause {
            body: bod.clone(),
            head: vec![HAtom::Exist {
                r: rrole,
                neg: false,
                c: fil,
                t: 0,
            }],
        });
        // domain-obligation propagation
        for (sup, path) in super_role_paths(role) {
            let ds: Vec<String> = domains.get(&sup).to_vec();
            for d in ds {
                if let Some(source) = bundle_projection_source.as_mut() {
                    let bundle = source
                        .functions
                        .iter()
                        .position(|candidate| candidate == f)
                        .expect("bundle evidence covers every emitted Skolem function");
                    source.domain_extras.push(BundleProjectionDomainExtra {
                        bundle,
                        path: path.clone(),
                        domain: BundleProjectionLit {
                            concept: d.clone(),
                            neg: false,
                        },
                    });
                }
                let dc = ids.cid(&d);
                ht.push(HtClause {
                    body: bod.clone(),
                    head: vec![HAtom::Concept {
                        neg: false,
                        c: dc,
                        t: 0,
                    }],
                });
            }
        }
    }

    // slot disjointness
    for (fi, fj) in &distinct_pairs {
        let ci = ids.cid(&format!("__slot__{}", fi));
        let cj = ids.cid(&format!("__slot__{}", fj));
        ht.push(HtClause {
            body: vec![
                HAtom::Concept {
                    neg: false,
                    c: ci,
                    t: 0,
                },
                HAtom::Concept {
                    neg: false,
                    c: cj,
                    t: 0,
                },
            ],
            head: vec![],
        });
    }

    // ---- passthrough (function-free) clauses ----
    for c in &passthrough {
        let mut vm = mk_varmap();
        let mut bod: Vec<HAtom> = Vec::new();
        let mut hed: Vec<HAtom> = Vec::new();
        let mut bad = false;
        for a in &c.body {
            match a {
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } => {
                    let v = vnum(&mut vm, name);
                    bod.push(HAtom::Concept {
                        neg: false,
                        c: ids.cid(concept),
                        t: v,
                    });
                }
                JAtom::Role {
                    role,
                    source: JTerm::Var { name: sn },
                    target: JTerm::Var { name: tn },
                } => {
                    let s = vnum(&mut vm, sn);
                    let t = vnum(&mut vm, tn);
                    bod.push(HAtom::Role {
                        r: ids.rid(role),
                        s,
                        t,
                    });
                }
                _ => bad = true,
            }
        }
        for a in &c.head {
            match a {
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } => {
                    if is_bottom(concept) {
                        continue;
                    }
                    let v = vnum(&mut vm, name);
                    hed.push(HAtom::Concept {
                        neg: false,
                        c: ids.cid(concept),
                        t: v,
                    });
                }
                JAtom::Role {
                    role,
                    source: JTerm::Var { name: sn },
                    target: JTerm::Var { name: tn },
                } => {
                    let s = vnum(&mut vm, sn);
                    let t = vnum(&mut vm, tn);
                    hed.push(HAtom::Role {
                        r: ids.rid(role),
                        s,
                        t,
                    });
                }
                _ => bad = true,
            }
        }
        if bad {
            if std::env::var_os("KM_HT_TRACE_DROPPED").is_some() {
                eprintln!(
                    "KM_HT_TRACE_DROPPED clause={}",
                    serde_json::to_string(c).unwrap_or_default()
                );
            }
            dropped += 1;
            continue;
        }
        ht.push(HtClause {
            body: bod,
            head: hed,
        });
    }

    // ---- eq clauses (≤n / functional / inverse-functional) ----
    // Semantic feature bit, independent of whether the optional first-class
    // `card_defs` encoding is selected. The equality scan below additionally
    // covers source functional/inverse-functional properties for which the
    // frontend does not necessarily emit CardMeta.
    let mut number = !cardinalities.is_empty();
    for c in &eq_clauses {
        let mut vm = mk_varmap();
        let mut bod: Vec<HAtom> = Vec::new();
        let mut hed: Vec<HAtom> = Vec::new();
        let mut bad = false;
        for a in &c.body {
            match a {
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } => {
                    let v = vnum(&mut vm, name);
                    bod.push(HAtom::Concept {
                        neg: false,
                        c: ids.cid(concept),
                        t: v,
                    });
                }
                JAtom::Role {
                    role,
                    source: JTerm::Var { name: sn },
                    target: JTerm::Var { name: tn },
                } => {
                    let s = vnum(&mut vm, sn);
                    let t = vnum(&mut vm, tn);
                    bod.push(HAtom::Role {
                        r: ids.rid(role),
                        s,
                        t,
                    });
                }
                JAtom::Eq {
                    left: JTerm::Var { name: ln },
                    right: JTerm::Var { name: rn },
                } => {
                    let s = vnum(&mut vm, ln);
                    let t = vnum(&mut vm, rn);
                    bod.push(HAtom::Eq { s, t });
                }
                _ => bad = true,
            }
        }
        for a in &c.head {
            match a {
                JAtom::Eq {
                    left: JTerm::Var { name: ln },
                    right: JTerm::Var { name: rn },
                } => {
                    let s = vnum(&mut vm, ln);
                    let t = vnum(&mut vm, rn);
                    hed.push(HAtom::Eq { s, t });
                }
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } => {
                    if is_bottom(concept) {
                        continue;
                    }
                    let v = vnum(&mut vm, name);
                    hed.push(HAtom::Concept {
                        neg: false,
                        c: ids.cid(concept),
                        t: v,
                    });
                }
                JAtom::Role {
                    role,
                    source: JTerm::Var { name: sn },
                    target: JTerm::Var { name: tn },
                } => {
                    let s = vnum(&mut vm, sn);
                    let t = vnum(&mut vm, tn);
                    hed.push(HAtom::Role {
                        r: ids.rid(role),
                        s,
                        t,
                    });
                }
                _ => bad = true,
            }
        }
        if bad {
            if std::env::var_os("KM_HT_TRACE_DROPPED").is_some() { eprintln!("KM_HT_TRACE_DROPPED clause={}", serde_json::to_string(c).unwrap_or_default()); }
            dropped += 1;
            continue;
        }
        if hed.iter().any(|h| matches!(h, HAtom::Eq { .. })) {
            number = true;
        }
        ht.push(HtClause {
            body: bod,
            head: hed,
        });
    }

    // ---- KM_HT_RULES: seed the ABox as named nominal nodes + fire DL-safe rules ----
    // Each named individual `a` becomes a nominal concept `__nom__a` (collected as a
    // nominal below, so the tableau seeds one root carrying it; the o-rule keeps all
    // `__nom__a` carriers identified). ABox facts attach to that node:
    //   q(a)      ⇒ {a} ⊑ q              : __nom__a(x) → q(x)
    //   r(a,b)    ⇒ {a} ⊑ ∃r.{b}         : __nom__a(x) → ∃r.__nom__b(x)
    //   a ≈ b     ⇒ {a} ⊑ {b}, {b} ⊑ {a} : the two nodes merge via the o-rule
    //   a ≠ b     ⇒ {a} ⊓ {b} ⊑ ⊥        : __nom__a(x) ∧ __nom__b(x) → ⊥
    // Every named node also carries the O-guard `__O__`, and every rule variable is
    // guarded by `__O__` so it only binds to a named individual (DL-safety): firing
    // over an anonymous ∃-successor would be unsound.
    if rules_active {
        use std::collections::BTreeSet;
        let mut individuals: BTreeSet<String> = BTreeSet::new();
        let mut note = |ind: &str, individuals: &mut BTreeSet<String>| {
            individuals.insert(ind.to_string());
        };
        for f in &abox_facts {
            match f {
                AboxFact::Concept(q, a) => {
                    note(a, &mut individuals);
                    if matches!(
                        q.as_str(),
                        "owl:Thing" | "http://www.w3.org/2002/07/owl#Thing" | "\u{22A4}"
                    ) {
                        continue;
                    }
                    let na = ids.cid(&nom_of(a));
                    let qc = ids.cid(q);
                    if is_bottom(q) {
                        ht.push(HtClause {
                            body: vec![HAtom::Concept {
                                neg: false,
                                c: na,
                                t: 0,
                            }],
                            head: vec![],
                        });
                    } else {
                        ht.push(HtClause {
                            body: vec![HAtom::Concept {
                                neg: false,
                                c: na,
                                t: 0,
                            }],
                            head: vec![HAtom::Concept {
                                neg: false,
                                c: qc,
                                t: 0,
                            }],
                        });
                    }
                }
                AboxFact::Role(r, a, b) => {
                    note(a, &mut individuals);
                    note(b, &mut individuals);
                    let na = ids.cid(&nom_of(a));
                    let nb = ids.cid(&nom_of(b));
                    let rr = ids.rid(r);
                    ht.push(HtClause {
                        body: vec![HAtom::Concept {
                            neg: false,
                            c: na,
                            t: 0,
                        }],
                        head: vec![HAtom::Exist {
                            r: rr,
                            neg: false,
                            c: nb,
                            t: 0,
                        }],
                    });
                }
                AboxFact::NegativeRole(r, a, b) => {
                    note(a, &mut individuals);
                    note(b, &mut individuals);
                    let na = ids.cid(&nom_of(a));
                    let nb = ids.cid(&nom_of(b));
                    let rr = ids.rid(r);
                    ht.push(HtClause {
                        body: vec![HAtom::Concept { neg: false, c: na, t: 0 },
                            HAtom::Concept { neg: false, c: nb, t: 1 },
                            HAtom::Role { r: rr, s: 0, t: 1 }],
                        head: vec![],
                    });
                }
                AboxFact::Same(a, b) => {
                    note(a, &mut individuals);
                    note(b, &mut individuals);
                    let na = ids.cid(&nom_of(a));
                    let nb = ids.cid(&nom_of(b));
                    ht.push(HtClause {
                        body: vec![HAtom::Concept {
                            neg: false,
                            c: na,
                            t: 0,
                        }],
                        head: vec![HAtom::Concept {
                            neg: false,
                            c: nb,
                            t: 0,
                        }],
                    });
                    ht.push(HtClause {
                        body: vec![HAtom::Concept {
                            neg: false,
                            c: nb,
                            t: 0,
                        }],
                        head: vec![HAtom::Concept {
                            neg: false,
                            c: na,
                            t: 0,
                        }],
                    });
                }
                AboxFact::Diff(a, b) => {
                    // `a ≉ b` over the nominal roots: each proxy denotes
                    // exactly one element (the worker seeds one root per
                    // proxy and merges every carrier into it), so the two
                    // individuals differ iff no element carries both
                    // proxies. The clause is entailed by the ontology, so it
                    // can only remove models the ontology does not have
                    // (2026-10-30; it was omitted without being counted).
                    note(a, &mut individuals);
                    note(b, &mut individuals);
                    let na = ids.cid(&nom_of(a));
                    let nb = ids.cid(&nom_of(b));
                    ht.push(HtClause {
                        body: vec![HAtom::Concept { neg: false, c: na, t: 0 },
                            HAtom::Concept { neg: false, c: nb, t: 0 }],
                        head: vec![],
                    });
                }
            }
        }
        // rule clauses: every variable carries an `__O__` guard; an `Ind(a)` term is
        // additionally pinned by `__nom__a`. SameIndividual atoms fire (body guard
        // = variable identification, head = derived equality); a DifferentIndividuals
        // atom has no sound fast-Ht encoding, so its rule is DEFERRED wholesale and
        // counted in `dropped` (sound: a lost constraint never invents an inconsistency).
        let oguard = ids.cid(O_GUARD);
        let redundant_transitivity = if std::env::var_os("KM_TRANSITIVE_RULE_REDUCE").is_some() {
            source_transitive_roles(clauses)
        } else { HashSet::new() };
        for rule in rules {
            if rule_redundant_under_transitivity(rule, &redundant_transitivity) {
                continue; // entailed by the retained source transitivity axiom
            }
            match build_rule_clauses(rule, &mut ids, oguard) {
                Some((cls, inds)) => {
                    for a in &inds {
                        note(a, &mut individuals);
                    }
                    ht.extend(cls);
                }
                None => dropped += 1,
            }
        }
        // Mark every named node with the O-guard: __nom__a(x) → __O__(x),
        // skipping only synthetic individuals introduced by KM in this run.
        for a in &individuals {
            if synthetic_individuals.iter().any(|s| s == a) {
                continue;
            }
            let na = ids.cid(&nom_of(a));
            ht.push(HtClause {
                body: vec![HAtom::Concept {
                    neg: false,
                    c: na,
                    t: 0,
                }],
                head: vec![HAtom::Concept {
                    neg: false,
                    c: oguard,
                    t: 0,
                }],
            });
        }
    }

    // ---- RBox edge clauses ----
    for (sub, sup) in &subrole_pairs {
        let rs = ids.rid(sub);
        let rp = ids.rid(sup);
        ht.push(HtClause {
            body: vec![HAtom::Role { r: rs, s: 0, t: 1 }],
            head: vec![HAtom::Role { r: rp, s: 0, t: 1 }],
        });
    }
    for (a, b) in &inverse_pairs {
        let ra = ids.rid(a);
        let rb = ids.rid(b);
        ht.push(HtClause {
            body: vec![HAtom::Role { r: ra, s: 0, t: 1 }],
            head: vec![HAtom::Role { r: rb, s: 1, t: 0 }],
        });
        ht.push(HtClause {
            body: vec![HAtom::Role { r: rb, s: 0, t: 1 }],
            head: vec![HAtom::Role { r: ra, s: 1, t: 0 }],
        });
    }
    let mut role_domains = Vec::new();
    let mut role_ranges = Vec::new();
    {
        let dom_keys: Vec<(String, Vec<String>)> = domains
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (r, ds) in dom_keys {
            let rr = ids.rid(&r);
            for d in ds {
                let dc = ids.cid(&d);
                role_domains.push((rr, dc));
                ht.push(HtClause {
                    body: vec![HAtom::Role { r: rr, s: 0, t: 1 }],
                    head: vec![HAtom::Concept {
                        neg: false,
                        c: dc,
                        t: 0,
                    }],
                });
            }
        }
        let ran_keys: Vec<(String, Vec<String>)> =
            ranges.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        for (r, cs) in ran_keys {
            let rr = ids.rid(&r);
            for cc in cs {
                let c1 = ids.cid(&cc);
                role_ranges.push((rr, c1));
                ht.push(HtClause {
                    body: vec![HAtom::Role { r: rr, s: 0, t: 1 }],
                    head: vec![HAtom::Concept {
                        neg: false,
                        c: c1,
                        t: 1,
                    }],
                });
            }
        }
    }

    // ---- nominals ----
    let mut nom_names: Vec<String> = ids
        .con_names
        .iter()
        .filter(|n| n.starts_with("__nom__"))
        .cloned()
        .collect();
    nom_names.sort();
    nom_names.dedup();
    let mut nominal_ids: Vec<usize> = nom_names.iter().map(|n| ids.con_id[n]).collect();

    // The SHOI/SHOIQ fence protects the CLASSIFICATION consumers (the fast Ht
    // has no sound nominal+inverse completion). It must not unseat the
    // rule-route ABox seeds: their only consumer is the KM_RULES_CONSISTENCY
    // check, which acts solely on a derived clash (every tableau step is a
    // sound consequence, so a clash is real regardless of the fragment), and
    // a "consistent" verdict merely falls through to normal classification.
    // Clearing the seeds here leaves the tableau rootless and turns a real
    // rule-induced inconsistency into a silent fall-through (the 2669/15516
    // regression).
    if !nominal_ids.is_empty()
        && !inverse_pairs.is_empty()
        && !rules_active
        && !(card_active && inverse_cardinality_role_separable)
    {
        fenced.push(Fenced {
            reason: "nominal+inverse(SHOI/SHOIQ)".into(),
            detail: format!(
                "{} nominal(s) together with inverse roles",
                nominal_ids.len()
            ),
        });
        // A separate complete-answer-or-defer worker may retain the nominal
        // roots and certify after search that it never used blocking.  The
        // missing SHOIQ NN/NI rule is a blocking repair rule, so a finite
        // completion that used no direct or indirect blocking has no omitted
        // NN/NI premise.  Keep the ordinary path fail-closed.
        if std::env::var_os("KM_HT_CERT_NO_BLOCKING").is_none() {
            nominal_ids = Vec::new();
        }
    }
    // Arm the SHIQ fence for BOTH inverse encodings: the RBox `inverse`/symmetric
    // pairs (`inverse_pairs`) and concept-position `ObjectInverseOf` roles
    // (`has_concept_inverse`, the `__inv__` bridge clauses). Without the second
    // disjunct a `≤n R⁻.C` ontology whose card transform was already refused above
    // still has `inverse_pairs` empty, so it would fall through to the
    // inverse-blind `ht_routable` fast Ht (which ignores `tin.inverse` bridges)
    // instead of the Konclude bridge / CB that handle inverse+number soundly.
    if (!inverse_pairs.is_empty() || has_concept_inverse)
        && number
        && !(card_active && inverse_cardinality_role_separable)
    {
        fenced.push(Fenced {
            reason: "inverse+number(SHIQ)".into(),
            detail: "inverse roles together with number restrictions".into(),
        });
    }

    // ---- transitivity: Horrocks-Sattler universal propagation ----
    if std::env::var_os("KM_HT_NO_TRANS_ENC").is_none() {
        let mut transitive_roles: std::collections::HashSet<usize> =
            std::collections::HashSet::new();
        for c in &ht {
            let rb: Vec<&HAtom> = c
                .body
                .iter()
                .filter(|a| matches!(a, HAtom::Role { .. }))
                .collect();
            let rh: Vec<&HAtom> = c
                .head
                .iter()
                .filter(|a| matches!(a, HAtom::Role { .. }))
                .collect();
            if c.body.len() == 2 && rb.len() == 2 && c.head.len() == 1 && rh.len() == 1 {
                if let (
                    HAtom::Role {
                        r: r1,
                        s: r1s,
                        t: r1t,
                    },
                    HAtom::Role {
                        r: r2,
                        s: r2s,
                        t: r2t,
                    },
                    HAtom::Role {
                        r: hr,
                        s: hs,
                        t: ht_,
                    },
                ) = (rb[0], rb[1], rh[0])
                {
                    let endpoints = if r1t == r2s {
                        Some((*r1s, *r2t))
                    } else if r2t == r1s {
                        Some((*r2s, *r1t))
                    } else {
                        None
                    };
                    if r1 == r2 && r2 == hr {
                        if let Some((start, end)) = endpoints {
                            if *hs == start && *ht_ == end && start != end {
                                transitive_roles.insert(*hr);
                            }
                        }
                    }
                }
            }
        }
        if !transitive_roles.is_empty() {
            let mut extra: Vec<HtClause> = Vec::new();
            let mut seen: std::collections::HashSet<(usize, usize)> =
                std::collections::HashSet::new();
            for c in &ht {
                let rb: Vec<&HAtom> = c
                    .body
                    .iter()
                    .filter(|a| matches!(a, HAtom::Role { .. }))
                    .collect();
                let cb: Vec<&HAtom> = c
                    .body
                    .iter()
                    .filter(|a| matches!(a, HAtom::Concept { .. }))
                    .collect();
                let ch: Vec<&HAtom> = c
                    .head
                    .iter()
                    .filter(|a| matches!(a, HAtom::Concept { .. }))
                    .collect();
                if c.body.len() == 2 && rb.len() == 1 && cb.len() == 1 {
                    if let (HAtom::Role { r, s: rs, t: rt }, HAtom::Concept { neg, c: uc, t: ut }) =
                        (rb[0], cb[0])
                    {
                        let any_ch_at_rt = ch
                            .iter()
                            .any(|cc| matches!(cc, HAtom::Concept { t, .. } if t == rt));
                        if transitive_roles.contains(r) && !*neg && ut == rs && any_ch_at_rt {
                            let key = (*r, *uc);
                            if !seen.contains(&key) {
                                seen.insert(key);
                                extra.push(HtClause {
                                    body: vec![
                                        HAtom::Role {
                                            r: *r,
                                            s: *rs,
                                            t: *rt,
                                        },
                                        HAtom::Concept {
                                            neg: false,
                                            c: *uc,
                                            t: *rs,
                                        },
                                    ],
                                    head: vec![HAtom::Concept {
                                        neg: false,
                                        c: *uc,
                                        t: *rt,
                                    }],
                                });
                            }
                        }
                    }
                }
            }
            ht.extend(extra);
        }
    }

    // ---- queries ----
    let mut queries: Vec<usize> = Vec::new();

    // ---- KM_ROLE_AUTOMATON: ∃R.C reachability closure over named classes ----
    // (see engine/src/frontend/preprocess.rs::role_automaton_reachability_clauses
    // for the full rationale; this is the post-cb_to_ht form that can see the
    // Exist atoms the clausifier's absorption produced).  Gated, additive,
    // default OFF.
    if std::env::var_os("KM_ROLE_AUTOMATON").is_some() {
        let extra = role_automaton_exist_reachability(&ht, &mut ids, &inverse_pairs);
        if !extra.is_empty() {
            if std::env::var_os("KM_HT_STATS").is_some() {
                eprintln!(
                    "cb_to_ht [role-automaton] +{} reachability clauses",
                    extra.len()
                );
            }
            ht.extend(extra);
        }
    }

    // ---- KM_HT_CARD: resolve the first-class number restrictions to ids ----
    let mut card_defs: Vec<CardDefJson> = Vec::new();
    if card_active {
        for cm in cardinalities {
            card_defs.push(CardDefJson {
                marker: ids.cid(&cm.marker),
                min: cm.min,
                n: cm.n,
                role: ids.rid(&cm.role),
                filler: ids.cid(&cm.filler),
                exact: exact_cardinality_marker_names.contains(&cm.marker),
            });
        }
    }
    // Query every named concept, including one that first gets an id as a
    // cardinality filler above: `A ⊑ ∃s2.≥3 s0.D` with `D` in no clause left
    // `D` out of the taxonomy on every HT card arm (tbox sweep card20044_0044).
    for (i, n) in ids.con_names.iter().enumerate() {
        if (named.contains(n) || !is_internal(n)) && !is_bottom(n) {
            queries.push(i);
        }
    }
    queries.sort();
    queries.dedup();

    let cardinality_exact_pairs = exact_cardinality_marker_pairs
        .iter()
        .map(|(maximum, minimum)| {
            let maximum = cardinalities
                .iter()
                .position(|definition| definition.marker == *maximum)
                .expect("exact maximum provenance references a cardinality definition");
            let minimum = cardinalities
                .iter()
                .position(|definition| definition.marker == *minimum)
                .expect("exact minimum provenance references a cardinality definition");
            CardinalityExactPairJson { maximum, minimum }
        })
        .collect();
    // Full family coverage is quadratic in the emitted witness family in the
    // worst case. It is evidence-only, so ordinary classification and ORE
    // benchmarks must not pay for it. The certified worker inherits this
    // checker variable from the orchestrator; unit tests exercise the same path.
    let cardinality_projection_complete = card_active
        && (cfg!(test) || std::env::var_os("KM_HT_LEAN_PROJECTION_CHECKER").is_some())
        && cardinality_expansion_complete(clauses, cardinalities);

    // ---- complementary-definer elimination (default ON) ----
    // Sound+complete since the completeness guard in elim_complements (never folds
    // a consequence-bearing pair that is not independently derivable). Opt out with
    // KM_NO_HT_EMELIM. Disabled under KM_HT_CARD: the `q`/`NQ` recognition markers
    // are a complementary pair (`⊤⊑q∨NQ`, `q⊓NQ⊑⊥`) that emelim would fold, which
    // would drop the NQ concept that carries the `≥(n+1)` recognition card_def.
    if card_defs.is_empty() && !rules_active && std::env::var_os("KM_NO_HT_EMELIM").is_none() {
        let (out, n_elim) = elim_complements(ht, &ids.con_names);
        ht = out;
        if std::env::var_os("KM_HT_STATS").is_some() {
            eprintln!(
                "cb_to_ht [emelim] eliminated {} complementary pairs",
                n_elim
            );
        }
    }

    // Konclude's implication absorber works over signed literals. EMELIM makes
    // those signs explicit by replacing an eliminated complement marker with
    // the retained concept at the opposite polarity. Normalize them into the
    // DL-clause orientation that the bridge can index: a negative head literal
    // becomes a positive body trigger, and a negative body literal becomes a
    // positive head literal. This is propositional literal movement, hence
    // logically equivalent and independent of the completion calculus.
    if std::env::var_os("KM_TRIGGER_ABSORB").is_some() {
        let (out, moved, dropped_tautologies) =
            normalize_signed_trigger_clauses(ht, definers, &ids.con_names);
        ht = out;
        if std::env::var_os("KM_HT_STATS").is_some() {
            eprintln!(
                "cb_to_ht [trigger-absorb] definers={} moved={} tautologies={}",
                definers.len(),
                moved,
                dropped_tautologies
            );
        }
    }

    // ---- entailed functionality (results/agents/2026-11-04/cb-nn1811) ----
    // Adds `R(0,1) ∧ R(0,2) → 1≈2` for every role whose functionality the
    // view entails through an at-most-1 clause with trivial guards. Exact:
    // each added clause is a consequence of the view, which keeps every
    // clause. Proof-carrying HT publication compares this view with its
    // source clause by clause, so it keeps the view unchanged.
    if !crate::tableau::ht_lean_certification_requested()
        && std::env::var_os("KM_HT_NO_ENTAILED_FUNCTIONAL").is_none()
    {
        let added = add_entailed_functional_clauses(&mut ht);
        if std::env::var_os("KM_HT_STATS").is_some() {
            eprintln!("cb_to_ht [entailed-functional] +{added} functional clauses");
        }
    }

    nominal_ids.sort();
    nominal_ids.dedup();
    // When `rules_active` converts without an RBox side channel (`rbox = None`),
    // inverse and symmetric roles reach `ht` as swapped-orientation role
    // clauses `R(x, y) -> S(y, x)`. Report `inverse = true` so the rule tableau
    // uses pairwise blocking and its SHOIQ gate sees those inverse roles.
    let has_swapped_role_clause = rules_active
        && ht.iter().any(|cl| {
            cl.head.iter().any(|h| {
                let HAtom::Role {
                    s: hs,
                    t: ht_var,
                    ..
                } = h
                else {
                    return false;
                };
                hs != ht_var
                    && cl.body.iter().any(|b| {
                        matches!(
                            b,
                            HAtom::Role { s: bs, t: bt, .. } if bs == ht_var && bt == hs
                        )
                    })
            })
        });
    // Source-mode TBox axioms can mention a role or concept that only appeared
    // under a synthetic `__inv__` marker in the clausifier output (e.g. a role
    // used solely inside `ObjectMinCardinality(n ObjectInverseOf(:g) ...)`).
    // Intern any missing source-axiom symbols at the end without shifting any
    // existing concept/role index, matching `convert_symbolic_source`.
    if !source_axioms.is_empty() {
        let (source_concepts, source_roles) = source_axiom_names(source_axioms);
        let mut queried: std::collections::HashSet<usize> = queries.iter().copied().collect();
        for concept in source_concepts {
            let idx = ids.cid(&concept);
            if named.contains(&concept) && queried.insert(idx) {
                queries.push(idx);
            }
        }
        for role in source_roles {
            ids.rid(&role);
        }
    }

    TInput {
        anytime_input: None,
        anytime_faithful: false,
        rule_data_roles: None,
        rule_source_classes: None,
        rule_source_abox: None,
        concepts: ids.con_names,
        roles: ids.rol_names,
        clauses: ht,
        direct_projection_source,
        mixed_projection_source,
        bundle_projection_source,
        queries,
        dropped,
        fenced,
        inverse: !inverse_pairs.is_empty() || has_swapped_role_clause,
        number,
        inverse_cardinality_role_separable,
        nominals: nominal_ids,
        nominal_abox: crate::json_io::NominalAboxMeta::default(),
        native_abox: NativeAboxJson::default(),
        card_defs,
        cardinality_exact_pairs,
        cardinality_projection_complete,
        chains: detected_chains,
        transitive: detected_transitive,
        role_domains,
        role_ranges,
        definers: definers.to_vec(),
        source_axioms: source_axioms.to_vec(),
        source_axioms_complete: !source_axioms.is_empty(),
        data_roles: Vec::new(),
    }
}

/// The plain functionality clause `R(0,1) ∧ R(0,2) → 1≈2`.
fn functional_clause(role: usize) -> HtClause {
    HtClause {
        body: vec![
            HAtom::Role { r: role, s: 0, t: 1 },
            HAtom::Role { r: role, s: 0, t: 2 },
        ],
        head: vec![HAtom::Eq { s: 1, t: 2 }],
    }
}

/// The role of a plain functionality clause `R(h,a) ∧ R(h,b) → a≈b`.
fn plain_functional_role(clause: &HtClause) -> Option<usize> {
    match (clause.body.as_slice(), clause.head.as_slice()) {
        (
            [HAtom::Role { r: r0, s: s0, t: t0 }, HAtom::Role { r: r1, s: s1, t: t1 }],
            [HAtom::Eq { s, t }],
        ) if r0 == r1
            && s0 == s1
            && t0 != t1
            && s0 != t0
            && s0 != t1
            && (s.min(t), s.max(t)) == (t0.min(t1), t0.max(t1)) =>
        {
            Some(*r0)
        }
        _ => None,
    }
}

/// Add the functionality clause of every role whose functionality the view
/// entails through an at-most-1 clause with trivial guards, and return how
/// many clauses it added.
///
/// Why. The frontend writes `⊤ ⊑ ≤1 R`, `ObjectPropertyDomain(R ≤1 R)` and
/// `InverseFunctionalObjectProperty` as at-most clauses qualified by
/// definers (`Q_1(1) ∧ Q_1(2) ∧ Q_0(0) ∧ R(0,1) ∧ R(0,2) → 1≈2` with
/// `→ Q_1(x)` and `→ Q_0(x)`) or in the shared-target orientation. The
/// native bridge flags a role functional only from the plain clause that
/// `FunctionalObjectProperty` produces (`bridge.rs`, functional scan), and
/// its satisfiable-expander cache refuses to absorb an existential at a
/// cached node whose role leads back to the ancestor only when that role is
/// functional or an at-most of it is already in the node's reapply queue
/// (Konclude's `isGeneratingConceptSatisfiableCachedAbsorpable`). Without
/// the flag the bridge missed `A ⊑ Q4` on nn1811 and on the four-axiom
/// reduction `r19` (`InverseObjectProperties(r s)`, `DisjointClasses(A C)`,
/// `⊤ ⊑ ≤1 s`, `¬Q4 ⊑ ∃r.∃s.C`).
///
/// Exactness. A concept is *universal* when the view derives it on every
/// element from unit facts by Horn clauses over one variable; it is
/// *implied at the source* (target) of `R` when the view derives it there
/// from one `R`-atom and universal or already implied concepts, closed
/// under one-variable Horn clauses and under the inverse and inclusion
/// clauses `R(0,1) → S(1,0)` and `R(0,1) → S(0,1)`. Each such derivation is
/// a chain of resolution steps with clauses of the view. An at-most-1
/// clause `G(h) ∧ F(a) ∧ F(b) ∧ R(h,a) ∧ R(h,b) → a≈b` whose concept atoms
/// are all universal or implied at their endpoint therefore entails
/// `R(h,a) ∧ R(h,b) → a≈b`; in the shared-target orientation
/// (`R(a,h) ∧ R(b,h)`) it entails the functionality of every `S` with
/// `S(0,1) → R(1,0)`. The pass only adds these consequences and keeps every
/// clause, so the view has the same models and every exact HT worker the
/// same answers.
fn add_entailed_functional_clauses(ht: &mut Vec<HtClause>) -> usize {
    use std::collections::{BTreeSet, HashMap, HashSet};
    fn positive_concept(atom: &HAtom) -> Option<(usize, usize)> {
        match atom {
            HAtom::Concept { neg: false, c, t } => Some((*c, *t)),
            _ => None,
        }
    }
    fn body_roles(clause: &HtClause) -> Vec<(usize, usize, usize)> {
        clause
            .body
            .iter()
            .filter_map(|atom| match atom {
                HAtom::Role { r, s, t } => Some((*r, *s, *t)),
                _ => None,
            })
            .collect()
    }
    // Every non-role body atom as a positive concept atom, or None.
    fn body_concepts(clause: &HtClause) -> Option<Vec<(usize, usize)>> {
        clause
            .body
            .iter()
            .filter(|atom| !matches!(atom, HAtom::Role { .. }))
            .map(positive_concept)
            .collect()
    }
    // The at-most-1 clauses that could entail a functionality, and the roles
    // that already have the plain clause. Without a candidate nothing can be
    // added, and the analysis below (linear in the view, but a view of
    // 100,000 clauses is common on ORE) is skipped.
    struct Candidate {
        role: usize,
        hub: usize,
        a: usize,
        b: usize,
        forward: bool,
        concepts: Vec<(usize, usize)>,
    }
    let mut candidates: Vec<Candidate> = Vec::new();
    let mut present: HashSet<usize> = HashSet::new();
    for clause in ht.iter() {
        if let Some(r) = plain_functional_role(clause) {
            present.insert(r);
            continue;
        }
        let [HAtom::Eq { s: e0, t: e1 }] = clause.head.as_slice() else { continue };
        let roles = body_roles(clause);
        let [(r0, s0, t0), (r1, s1, t1)] = roles.as_slice() else { continue };
        if r0 != r1 {
            continue;
        }
        // Forward: R(h,a) ∧ R(h,b); shared target: R(a,h) ∧ R(b,h).
        let (hub, a, b, forward) = if s0 == s1 && t0 != t1 {
            (*s0, *t0, *t1, true)
        } else if t0 == t1 && s0 != s1 {
            (*t0, *s0, *s1, false)
        } else {
            continue;
        };
        if hub == a || hub == b || (*e0.min(e1), *e0.max(e1)) != (a.min(b), a.max(b)) {
            continue;
        }
        let Some(concepts) = body_concepts(clause) else { continue };
        candidates.push(Candidate { role: *r0, hub, a, b, forward, concepts });
    }
    if candidates.is_empty() {
        return 0;
    }
    // Role links `R(0,1) → S(1,0)` (inverse, swapped) and `R(0,1) → S(0,1)`
    // (inclusion), as (R, S, swapped).
    let mut links: Vec<(usize, usize, bool)> = Vec::new();
    for clause in ht.iter() {
        if let ([HAtom::Role { r, s, t }], [HAtom::Role { r: q, s: hs, t: hd }]) =
            (clause.body.as_slice(), clause.head.as_slice())
        {
            if s == t {
                continue;
            }
            if hs == t && hd == s {
                links.push((*r, *q, true));
            } else if hs == s && hd == t {
                links.push((*r, *q, false));
            }
        }
    }
    // The implied concepts of a candidate role depend on its own clauses and,
    // through the links, on the roles it links to: nothing else is consulted.
    let mut relevant: HashSet<usize> = candidates.iter().map(|c| c.role).collect();
    loop {
        let before = relevant.len();
        for &(r, q, _) in &links {
            if relevant.contains(&r) {
                relevant.insert(q);
            }
        }
        if relevant.len() == before {
            break;
        }
    }
    // Universal concepts: the closure of unit facts under one-variable Horn
    // clauses with positive concept atoms (forward chaining with one counter
    // per clause).
    let mut universal: HashSet<usize> = HashSet::new();
    let mut horn_bodies: Vec<Vec<usize>> = Vec::new();
    let mut head_of: Vec<usize> = Vec::new();
    let mut watch: HashMap<usize, Vec<usize>> = HashMap::new();
    {
        let mut need: Vec<usize> = Vec::new();
        let mut queue: Vec<usize> = Vec::new();
        for clause in ht.iter() {
            let [head] = clause.head.as_slice() else { continue };
            let Some((c, t)) = positive_concept(head) else { continue };
            let mut body: Vec<usize> = Vec::with_capacity(clause.body.len());
            let mut eligible = true;
            for atom in &clause.body {
                match positive_concept(atom) {
                    Some((b, bt)) if bt == t => body.push(b),
                    _ => {
                        eligible = false;
                        break;
                    }
                }
            }
            if !eligible {
                continue;
            }
            body.sort_unstable();
            body.dedup();
            let index = need.len();
            need.push(body.len());
            head_of.push(c);
            if body.is_empty() {
                queue.push(c);
            } else {
                for &b in &body {
                    watch.entry(b).or_default().push(index);
                }
            }
            horn_bodies.push(body);
        }
        while let Some(c) = queue.pop() {
            if !universal.insert(c) {
                continue;
            }
            if let Some(indices) = watch.get(&c) {
                for &i in indices {
                    need[i] -= 1;
                    if need[i] == 0 {
                        queue.push(head_of[i]);
                    }
                }
            }
        }
    }
    // (role, end, concept): the concept holds at the source (end `false`) or
    // target (end `true`) of every role atom. Only relevant roles are tracked.
    let mut implied: BTreeSet<(usize, bool, usize)> = BTreeSet::new();
    let holds = |implied: &BTreeSet<(usize, bool, usize)>, role: usize, end: bool, c: usize| {
        universal.contains(&c) || implied.contains(&(role, end, c))
    };
    struct OneRole {
        r: usize,
        s: usize,
        u: usize,
        c: usize,
        t: usize,
        concepts: Vec<(usize, usize)>,
    }
    let mut one_role: Vec<OneRole> = Vec::new();
    for clause in ht.iter() {
        let [head] = clause.head.as_slice() else { continue };
        let Some((c, t)) = positive_concept(head) else { continue };
        if clause.body.len() == 1
            && matches!(clause.body[0], HAtom::Role { r, s, t: u } if s != u && (t == s || t == u) && relevant.contains(&r))
        {
            if let HAtom::Role { r, s, t: u } = clause.body[0] {
                one_role.push(OneRole {
                    r,
                    s,
                    u,
                    c,
                    t,
                    concepts: Vec::new(),
                });
            }
            continue;
        }
        let Some(concepts) = body_concepts(clause) else { continue };
        if let [(r, s, u)] = body_roles(clause).as_slice() {
            if s != u && (t == *s || t == *u) && relevant.contains(r) {
                one_role.push(OneRole { r: *r, s: *s, u: *u, c, t, concepts });
            }
        }
    }
    let mut pending_horn: Vec<(usize, bool, usize)> = Vec::new();
    loop {
        let mut changed = false;
        for rule in &one_role {
            let ok = rule.concepts.iter().all(|&(b, bt)| {
                (bt == rule.s && holds(&implied, rule.r, false, b))
                    || (bt == rule.u && holds(&implied, rule.r, true, b))
            });
            if ok && !universal.contains(&rule.c) && implied.insert((rule.r, rule.t == rule.u, rule.c)) {
                pending_horn.push((rule.r, rule.t == rule.u, rule.c));
                changed = true;
            }
        }
        while let Some((r, e, b)) = pending_horn.pop() {
            if let Some(indices) = watch.get(&b) {
                for &idx in indices {
                    let c = head_of[idx];
                    if !holds(&implied, r, e, c)
                        && horn_bodies[idx]
                            .iter()
                            .all(|&bc| holds(&implied, r, e, bc))
                        && implied.insert((r, e, c))
                    {
                        pending_horn.push((r, e, c));
                        changed = true;
                    }
                }
            }
        }
        for &(r, q, swapped) in &links {
            if !relevant.contains(&r) {
                continue;
            }
            // r(x,y) → q(y,x) (or q(x,y)): what holds at an end of every
            // q-atom holds at the matching end of every r-atom.
            let from_q: Vec<(bool, usize)> = implied
                .range((q, false, 0)..=(q, true, usize::MAX))
                .map(|&(_, e, c)| (e, c))
                .collect();
            for (e, c) in from_q {
                if !universal.contains(&c) && implied.insert((r, e ^ swapped, c)) {
                    pending_horn.push((r, e ^ swapped, c));
                    changed = true;
                }
            }
        }
        while let Some((r, e, b)) = pending_horn.pop() {
            if let Some(indices) = watch.get(&b) {
                for &idx in indices {
                    let c = head_of[idx];
                    if !holds(&implied, r, e, c)
                        && horn_bodies[idx]
                            .iter()
                            .all(|&bc| holds(&implied, r, e, bc))
                        && implied.insert((r, e, c))
                    {
                        pending_horn.push((r, e, c));
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut functional: BTreeSet<usize> = BTreeSet::new();
    for cand in &candidates {
        // The hub is the source of R in the forward orientation.
        let trivial = cand.concepts.iter().all(|&(c, t)| {
            if t == cand.hub {
                holds(&implied, cand.role, !cand.forward, c)
            } else if t == cand.a || t == cand.b {
                holds(&implied, cand.role, cand.forward, c)
            } else {
                false
            }
        });
        if !trivial {
            continue;
        }
        if cand.forward {
            functional.insert(cand.role);
        } else {
            for &(s, q, swapped) in &links {
                if swapped && q == cand.role {
                    functional.insert(s);
                }
            }
        }
    }
    let mut added = 0;
    for role in functional {
        if present.insert(role) {
            ht.push(functional_clause(role));
            added += 1;
        }
    }
    added
}

/// The first version of the pass (quadratic in the view), kept to test the
/// current one against it.
#[cfg(test)]
fn add_entailed_functional_clauses_reference(ht: &mut Vec<HtClause>) -> usize {
    use std::collections::{BTreeSet, HashSet};
    fn positive_concept(atom: &HAtom) -> Option<(usize, usize)> {
        match atom {
            HAtom::Concept { neg: false, c, t } => Some((*c, *t)),
            _ => None,
        }
    }
    fn body_roles(clause: &HtClause) -> Vec<(usize, usize, usize)> {
        clause
            .body
            .iter()
            .filter_map(|atom| match atom {
                HAtom::Role { r, s, t } => Some((*r, *s, *t)),
                _ => None,
            })
            .collect()
    }
    // Every non-role body atom as a positive concept atom, or None.
    fn body_concepts(clause: &HtClause) -> Option<Vec<(usize, usize)>> {
        clause
            .body
            .iter()
            .filter(|atom| !matches!(atom, HAtom::Role { .. }))
            .map(positive_concept)
            .collect()
    }
    // Universal concepts: the closure of unit facts under one-variable Horn
    // clauses with positive concept atoms.
    let mut universal: HashSet<usize> = HashSet::new();
    loop {
        let before = universal.len();
        for clause in ht.iter() {
            let [head] = clause.head.as_slice() else { continue };
            let Some((c, t)) = positive_concept(head) else { continue };
            if universal.contains(&c) {
                continue;
            }
            if clause.body.iter().all(|atom| {
                matches!(positive_concept(atom), Some((b, bt)) if bt == t && universal.contains(&b))
            }) {
                universal.insert(c);
            }
        }
        if universal.len() == before {
            break;
        }
    }
    // Role links `R(0,1) → S(1,0)` (inverse, swapped) and `R(0,1) → S(0,1)`
    // (inclusion), as (R, S, swapped).
    let mut links: Vec<(usize, usize, bool)> = Vec::new();
    for clause in ht.iter() {
        if let ([HAtom::Role { r, s, t }], [HAtom::Role { r: q, s: hs, t: hd }]) =
            (clause.body.as_slice(), clause.head.as_slice())
        {
            if s == t {
                continue;
            }
            if hs == t && hd == s {
                links.push((*r, *q, true));
            } else if hs == s && hd == t {
                links.push((*r, *q, false));
            }
        }
    }
    // (role, end, concept): the concept holds at the source (end `false`) or
    // target (end `true`) of every role atom.
    let mut implied: BTreeSet<(usize, bool, usize)> = BTreeSet::new();
    let holds = |implied: &BTreeSet<(usize, bool, usize)>, role: usize, end: bool, c: usize| {
        universal.contains(&c) || implied.contains(&(role, end, c))
    };
    loop {
        let before = implied.len();
        for clause in ht.iter() {
            let [head] = clause.head.as_slice() else { continue };
            let Some((c, t)) = positive_concept(head) else { continue };
            let Some(concepts) = body_concepts(clause) else { continue };
            match body_roles(clause).as_slice() {
                // R(s,u) ∧ concepts on s or u → C(s) or C(u).
                [(r, s, u)] if s != u && (t == *s || t == *u) => {
                    let ok = concepts.iter().all(|&(b, bt)| {
                        (bt == *s && holds(&implied, *r, false, b))
                            || (bt == *u && holds(&implied, *r, true, b))
                    });
                    if ok {
                        implied.insert((*r, t == *u, c));
                    }
                }
                // Concepts on the head variable → C, at every role end.
                [] => {
                    let ends: BTreeSet<(usize, bool)> =
                        implied.iter().map(|&(r, e, _)| (r, e)).collect();
                    for (r, e) in ends {
                        if concepts.iter().all(|&(b, bt)| bt == t && holds(&implied, r, e, b)) {
                            implied.insert((r, e, c));
                        }
                    }
                }
                _ => {}
            }
        }
        for &(r, q, swapped) in &links {
            // r(x,y) → q(y,x) (or q(x,y)): what holds at an end of every
            // q-atom holds at the matching end of every r-atom.
            let from_q: Vec<(bool, usize)> = implied
                .iter()
                .filter(|&&(role, _, _)| role == q)
                .map(|&(_, e, c)| (e, c))
                .collect();
            for (e, c) in from_q {
                implied.insert((r, e ^ swapped, c));
            }
        }
        if implied.len() == before {
            break;
        }
    }
    let mut functional: BTreeSet<usize> = BTreeSet::new();
    let mut present: HashSet<usize> = HashSet::new();
    for clause in ht.iter() {
        if let Some(r) = plain_functional_role(clause) {
            present.insert(r);
            continue;
        }
        let [HAtom::Eq { s: e0, t: e1 }] = clause.head.as_slice() else { continue };
        let roles = body_roles(clause);
        let [(r0, s0, t0), (r1, s1, t1)] = roles.as_slice() else { continue };
        if r0 != r1 {
            continue;
        }
        // Forward: R(h,a) ∧ R(h,b); shared target: R(a,h) ∧ R(b,h).
        let (hub, a, b, forward) = if s0 == s1 && t0 != t1 {
            (*s0, *t0, *t1, true)
        } else if t0 == t1 && s0 != s1 {
            (*t0, *s0, *s1, false)
        } else {
            continue;
        };
        if hub == a || hub == b || (*e0.min(e1), *e0.max(e1)) != (a.min(b), a.max(b)) {
            continue;
        }
        let Some(concepts) = body_concepts(clause) else { continue };
        // The hub is the source of R in the forward orientation.
        let trivial = concepts.iter().all(|&(c, t)| {
            if t == hub {
                holds(&implied, *r0, !forward, c)
            } else if t == a || t == b {
                holds(&implied, *r0, forward, c)
            } else {
                false
            }
        });
        if !trivial {
            continue;
        }
        if forward {
            functional.insert(*r0);
        } else {
            for &(s, q, swapped) in &links {
                if swapped && q == *r0 {
                    functional.insert(s);
                }
            }
        }
    }
    let mut added = 0;
    for role in functional {
        if present.insert(role) {
            ht.push(functional_clause(role));
            added += 1;
        }
    }
    added
}

#[cfg(test)]
mod entailed_functional_tests {
    use super::{add_entailed_functional_clauses, functional_clause, HAtom, HtClause};

    fn c(c: usize, t: usize) -> HAtom {
        HAtom::Concept { neg: false, c, t }
    }
    fn r(r: usize, s: usize, t: usize) -> HAtom {
        HAtom::Role { r, s, t }
    }
    fn eq(s: usize, t: usize) -> HAtom {
        HAtom::Eq { s, t }
    }
    fn cl(body: Vec<HAtom>, head: Vec<HAtom>) -> HtClause {
        HtClause { body, head }
    }
    fn added(mut ht: Vec<HtClause>) -> Vec<HtClause> {
        let before = ht.len();
        let n = add_entailed_functional_clauses(&mut ht);
        assert_eq!(ht.len(), before + n);
        ht.split_off(before)
    }

    /// `⊤ ⊑ ≤1 s` as the frontend writes it: `→ Q1`, `→ Q0`,
    /// `Q1(1) ∧ Q1(2) ∧ Q0(0) ∧ s(0,1) ∧ s(0,2) → 1≈2`.
    #[test]
    fn top_guarded_at_most_one_adds_functionality() {
        let _test_env = crate::test_env::write();
        let ht = vec![
            cl(vec![], vec![c(1, 0)]),
            cl(vec![], vec![c(0, 0)]),
            cl(vec![c(1, 1), c(1, 2), c(0, 0), r(0, 0, 1), r(0, 0, 2)], vec![eq(1, 2)]),
        ];
        assert_eq!(added(ht), vec![functional_clause(0)]);
    }

    /// `ObjectPropertyDomain(s ≤1 s)`: the guard holds at the source of
    /// every `s`-atom (`Q1(1) ∧ s(0,1) → Q0(0)`, `Q0 → Q2`).
    #[test]
    fn domain_guard_is_implied_by_the_role_atom() {
        let _test_env = crate::test_env::write();
        let ht = vec![
            cl(vec![], vec![c(1, 0)]),
            cl(vec![c(1, 1), r(0, 0, 1)], vec![c(0, 0)]),
            cl(vec![c(0, 0)], vec![c(2, 0)]),
            cl(vec![c(1, 1), c(1, 2), c(2, 0), r(0, 0, 1), r(0, 0, 2)], vec![eq(1, 2)]),
        ];
        assert_eq!(added(ht), vec![functional_clause(0)]);
    }

    /// `InverseFunctional(r)` with `s = r⁻`: `r(1,0) ∧ r(2,0) → 1≈2` and
    /// `s(0,1) → r(1,0)` entail the functionality of `s` (role 1).
    #[test]
    fn shared_target_adds_functionality_of_the_inverse_name() {
        let _test_env = crate::test_env::write();
        let ht = vec![
            cl(vec![r(0, 1, 0), r(0, 2, 0)], vec![eq(1, 2)]),
            cl(vec![r(1, 0, 1)], vec![r(0, 1, 0)]),
            cl(vec![r(0, 0, 1)], vec![r(1, 1, 0)]),
        ];
        assert_eq!(added(ht), vec![functional_clause(1)]);
    }

    /// The pass equals its first (quadratic) version on random small views
    /// that mix unit facts, one-variable Horn clauses, role-guarded
    /// implications, role links, at-most clauses in both orientations and
    /// plain functionality clauses.
    #[test]
    fn matches_the_reference_on_random_views() {
        let _test_env = crate::test_env::write();
        use super::add_entailed_functional_clauses_reference;
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = move |n: usize| -> usize {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((state >> 33) as usize) % n
        };
        let mut nonempty = 0;
        for case in 0..6000 {
            let mut ht: Vec<HtClause> = Vec::new();
            for _ in 0..(2 + next(10)) {
                let role = next(3);
                let clause = match next(9) {
                    0 => cl(vec![], vec![c(next(5), next(3))]),
                    1 => cl(vec![c(next(5), 0)], vec![c(next(5), 0)]),
                    2 => cl(vec![c(next(5), 0), c(next(5), 0)], vec![c(next(5), 0)]),
                    3 => cl(vec![c(next(5), 1), r(role, 0, 1)], vec![c(next(5), 0)]),
                    4 => cl(vec![c(next(5), 0), r(role, 0, 1)], vec![c(next(5), 1)]),
                    5 => {
                        let to = next(3);
                        let head = if next(2) == 0 { r(to, 1, 0) } else { r(to, 0, 1) };
                        cl(vec![r(role, 0, 1)], vec![head])
                    }
                    6 => cl(
                        vec![c(next(5), 1), c(next(5), 2), c(next(5), 0), r(role, 0, 1), r(role, 0, 2)],
                        vec![eq(1, 2)],
                    ),
                    7 => cl(
                        vec![c(next(5), 1), c(next(5), 2), c(next(5), 0), r(role, 1, 0), r(role, 2, 0)],
                        vec![eq(1, 2)],
                    ),
                    _ => cl(vec![r(role, 0, 1), r(role, 0, 2)], vec![eq(1, 2)]),
                };
                ht.push(clause);
            }
            let mut fast = ht.clone();
            let mut slow = ht.clone();
            let n_fast = add_entailed_functional_clauses(&mut fast);
            let n_slow = add_entailed_functional_clauses_reference(&mut slow);
            assert_eq!(n_fast, n_slow, "case {case}: {ht:?}");
            assert_eq!(fast, slow, "case {case}: {ht:?}");
            if n_fast > 0 {
                nonempty += 1;
            }
        }
        assert!(nonempty > 100, "the generator rarely adds a clause: {nonempty}");
    }

    /// A guard or filler that the view does not force (`D ⊑ ≤1 s`,
    /// `⊤ ⊑ ≤1 s.C`), a negative literal, an existing functionality clause
    /// and a shared target without an inverse name add nothing.
    #[test]
    fn nontrivial_guards_and_fillers_add_nothing() {
        let _test_env = crate::test_env::write();
        let guarded = vec![
            cl(vec![], vec![c(1, 0)]),
            cl(vec![c(1, 1), c(1, 2), c(5, 0), r(0, 0, 1), r(0, 0, 2)], vec![eq(1, 2)]),
        ];
        assert!(added(guarded).is_empty());
        let qualified = vec![
            cl(vec![], vec![c(0, 0)]),
            cl(vec![c(5, 1), c(5, 2), c(0, 0), r(0, 0, 1), r(0, 0, 2)], vec![eq(1, 2)]),
        ];
        assert!(added(qualified).is_empty());
        let negative = vec![cl(
            vec![HAtom::Concept { neg: true, c: 3, t: 0 }, r(0, 0, 1), r(0, 0, 2)],
            vec![eq(1, 2)],
        )];
        assert!(added(negative).is_empty());
        let present = vec![cl(vec![r(0, 0, 1), r(0, 0, 2)], vec![eq(1, 2)])];
        assert!(added(present).is_empty());
        let no_inverse = vec![cl(vec![r(0, 1, 0), r(0, 2, 0)], vec![eq(1, 2)])];
        assert!(added(no_inverse).is_empty());
        // A universal concept needs a unit fact: `Q0 → Q1` alone forces nothing.
        let not_universal = vec![
            cl(vec![c(0, 0)], vec![c(1, 0)]),
            cl(vec![c(1, 1), c(1, 2), r(0, 0, 1), r(0, 0, 2)], vec![eq(1, 2)]),
        ];
        assert!(added(not_universal).is_empty());
    }
}

fn normalize_signed_trigger_clauses(
    ht: Vec<HtClause>,
    _definers: &[crate::json_io::DefinerMeta],
    _con_names: &[String],
) -> (Vec<HtClause>, usize, usize) {
    let mut out = Vec::with_capacity(ht.len());
    let mut moved = 0usize;
    let mut dropped_tautologies = 0usize;
    for cl in ht {
        let mut body = Vec::with_capacity(cl.body.len() + cl.head.len());
        let mut head = Vec::with_capacity(cl.body.len() + cl.head.len());
        for atom in cl.body {
            match atom {
                HAtom::Concept { neg: true, c, t } => {
                    head.push(HAtom::Concept { neg: false, c, t });
                    moved += 1;
                }
                other => body.push(other),
            }
        }
        for atom in cl.head {
            match atom {
                HAtom::Concept { neg: true, c, t } => {
                    body.push(HAtom::Concept { neg: false, c, t });
                    moved += 1;
                }
                other => head.push(other),
            }
        }
        body.sort_by_key(hatom_sort_key);
        body.dedup();
        head.sort_by_key(hatom_sort_key);
        head.dedup();
        if body.iter().any(|a| head.contains(a)) {
            dropped_tautologies += 1;
            continue;
        }
        out.push(HtClause { body, head });
    }
    (out, moved, dropped_tautologies)
}

fn hatom_sort_key(a: &HAtom) -> (u8, usize, usize, usize, bool) {
    match a {
        HAtom::Concept { neg, c, t } => (0, *c, *t, 0, *neg),
        HAtom::Role { r, s, t } => (1, *r, *s, *t, false),
        HAtom::Eq { s, t } => (2, *s, *t, 0, false),
        HAtom::Exist { r, neg, c, t } => (3, *r, *c, *t, *neg),
    }
}

#[cfg(test)]
mod native_abox_install_tests {
    use super::*;
    use crate::frontend::syntax::Concept;
    use crate::json_io::{NominalAboxMeta, NominalIndividualMeta, NominalRoleAssertionMeta};

    #[test]
    fn symbolic_inverse_source_names_keep_existing_ids_and_public_queries() {
        let _test_env = crate::test_env::write();
        use crate::frontend::{normalise::normalise_symbolic_cardinality,
            syntax::{Axiom, Ontology, Role}};
        let mut ontology = Ontology::new();
        ontology.add(Axiom::SubClassOf(Concept::Name("A".into()), Concept::AtLeast(
            3, Role::Inverse("r".into()), Box::new(Concept::Name("F".into())))));
        let (clauses, _, hooks) = normalise_symbolic_cardinality(&ontology).unwrap();
        let clauses: Vec<_> = clauses.into_iter().map(crate::frontend::clauses::clause_into_json).collect();
        let named = ["A".to_owned(), "F".to_owned()].into_iter().collect();
        let original = convert(&clauses, None, &named, &hooks.cardinalities,
            &hooks.definers, &hooks.source_axioms, false, &[], false);
        let input = convert_symbolic_source(&clauses, None, &named, &hooks,
            &NominalAboxMeta::default()).unwrap();
        assert_eq!(&input.concepts[..original.concepts.len()], original.concepts.as_slice());
        assert_eq!(&input.roles[..original.roles.len()], original.roles.as_slice());
        assert!(input.roles.iter().any(|role| role == "r"));
        let filler = input.concepts.iter().position(|concept| concept == "F").unwrap();
        assert!(input.queries.contains(&filler));
        assert_eq!(input.queries.iter().copied().collect::<std::collections::HashSet<_>>().len(),
            input.queries.len());
    }

    #[test]
    fn symbolic_source_handoff_preserves_large_bounds_and_rejects_tampering() {
        let _test_env = crate::test_env::write();
        use crate::frontend::{normalise::normalise_symbolic_cardinality,
            syntax::{Axiom, Ontology, Role}};
        let mut ontology = Ontology::new();
        ontology.add(Axiom::SubClassOf(Concept::Name("A".into()), Concept::AtLeast(
            1_000_000, Role::Name("r".into()), Box::new(Concept::Name("F".into())))));
        let (clauses, _, hooks) = normalise_symbolic_cardinality(&ontology).unwrap();
        let clauses: Vec<_> = clauses.into_iter().map(crate::frontend::clauses::clause_into_json).collect();
        let mut input = convert_symbolic_source(&clauses, None, &Default::default(), &hooks,
            &NominalAboxMeta::default()).unwrap();
        assert!(input.card_defs.is_empty());
        assert!(validate_symbolic_source_handoff(&input, &hooks).is_ok());
        let roles = input.roles.clone();
        input.roles.clear();
        assert!(validate_symbolic_source_handoff(&input, &hooks).is_err());
        input.roles = roles;
        let concepts = input.concepts.clone();
        input.concepts.retain(|name| name != "F");
        assert!(validate_symbolic_source_handoff(&input, &hooks).is_err());
        input.concepts = concepts;
        input.source_axioms.clear();
        assert!(validate_symbolic_source_handoff(&input, &hooks).is_err());
        input.source_axioms = hooks.source_axioms.clone();
        input.definers.pop();
        assert!(validate_symbolic_source_handoff(&input, &hooks).is_err());
        input.definers = hooks.definers.clone();
        input.dropped = 1;
        assert!(validate_symbolic_source_handoff(&input, &hooks).is_err());
    }

    #[test]
    fn datatype_relations_keep_singleton_equality_and_value_clashes() {
        let _test_env = crate::test_env::write();
        let names = ["__dt__string", "__dt__float",
            "__dt__val__\"label\"^^xsd:string", "__dt__val__\"1.0\"^^xsd:float",
            "__dt__val__\"2.0\"^^xsd:float"].into_iter().map(str::to_owned).collect();
        let clauses: Vec<_> = crate::frontend::datatypes::datatype_relation_clauses(&names, 8)
            .into_iter().map(crate::frontend::clauses::clause_into_json).collect();
        let input = convert(&clauses, None, &Default::default(), &[], &[], &[], false, &[], false);
        assert_eq!(input.dropped, 0);
        for source in &clauses {
            let mut variables = mk_varmap();
            let mut encode = |atom: &JAtom| match atom {
                JAtom::Concept { concept, term: JTerm::Var { name } } => HAtom::Concept {
                    neg: false, c: input.concepts.iter().position(|c| c == concept).unwrap(),
                    t: vnum(&mut variables, name),
                },
                JAtom::Eq { left: JTerm::Var { name: left }, right: JTerm::Var { name: right } } =>
                    HAtom::Eq { s: vnum(&mut variables, left), t: vnum(&mut variables, right) },
                _ => panic!("unexpected datatype relation atom"),
            };
            let body: Vec<_> = source.body.iter().map(&mut encode).collect();
            let head: Vec<_> = source.head.iter().map(&mut encode).collect();
            assert!(input.clauses.iter().any(|clause| clause.body == body && clause.head == head),
                "datatype relation lost in conversion");
        }
    }

    #[test]
    fn symbolic_handoff_rejects_lost_or_changed_bounds_and_abox() {
        let _test_env = crate::test_env::write();
        let bounds = vec![crate::json_io::CardMeta {
            marker: "A".into(), min: true, n: 1_000_000, role: "r".into(), filler: "F".into(),
        }];
        let mut input = TInput {
            concepts: vec!["A".into(), "F".into()], roles: vec!["r".into()], number: true,
            card_defs: vec![CardDefJson { marker: 0, min: true, n: 1_000_000, role: 0, filler: 1, exact: false }],
            ..TInput::default()
        };
        assert!(validate_symbolic_cardinality_handoff(&input, &bounds).is_ok());
        input.dropped = 714;
        assert!(validate_symbolic_cardinality_handoff(&input, &bounds).is_err());
        input.dropped = 0;
        input.card_defs[0].n = 999_999;
        assert!(validate_symbolic_cardinality_handoff(&input, &bounds).is_err());
        input.card_defs[0].n = 1_000_000;
        input.card_defs[0].filler = 2;
        assert!(validate_symbolic_cardinality_handoff(&input, &bounds).is_err());
        input.card_defs[0].filler = 1;
        input.card_defs.push(input.card_defs[0].clone());
        assert!(validate_symbolic_cardinality_handoff(&input, &bounds).is_err());
        input.card_defs.clear();
        assert!(validate_symbolic_cardinality_handoff(&input, &bounds).is_err());
    }

    #[test]
    fn checked_symbolic_converter_preserves_bounds_and_rejects_datatype_decline() {
        let _test_env = crate::test_env::write();
        use crate::frontend::{normalise::normalise_symbolic_cardinality, syntax::{Axiom, Ontology, Role}};
        let mut ontology = Ontology::new();
        ontology.add(Axiom::SubClassOf(Concept::Name("A".into()), Concept::AtLeast(
            3, Role::Name("r".into()), Box::new(Concept::Name("F".into())))));
        let (clauses, _, hooks) = normalise_symbolic_cardinality(&ontology).unwrap();
        let mut clauses: Vec<_> = clauses.into_iter().map(crate::frontend::clauses::clause_into_json).collect();
        let named = ["A".to_string(), "F".to_string()].into_iter().collect();
        let input = convert_symbolic_cardinality(&clauses, None, &named, &hooks,
            &NominalAboxMeta::default(), &[], false).expect("complete native bounds");
        assert_eq!(input.card_defs.len(), hooks.cardinalities.len());
        assert_eq!(input.dropped, 0);
        clauses.push(JClause { body: Vec::new(), head: vec![JAtom::Concept {
            concept: "__dt__integer".into(), term: JTerm::Var { name: "x".into() },
        }] });
        assert!(convert_symbolic_cardinality(&clauses, None, &named, &hooks,
            &NominalAboxMeta::default(), &[], false).is_err());
    }

    #[test]
    fn absent_typed_abox_is_an_identity_without_a_coverage_flag() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput {
            concepts: vec!["A".into()],
            clauses: vec![HtClause {
                body: Vec::new(),
                head: vec![HAtom::Concept {
                    neg: false,
                    c: 0,
                    t: 0,
                }],
            }],
            ..TInput::default()
        };
        let before = tin.clone();
        assert!(install_nominal_abox(&mut tin, &NominalAboxMeta::default()));
        assert_eq!(tin.concepts, before.concepts);
        assert_eq!(tin.clauses, before.clauses);
        assert_eq!(tin.native_abox, before.native_abox);
        assert!(tin.fenced.is_empty());
    }

    fn individual(name: &str, proxy: &str, marker: Option<&str>) -> NominalIndividualMeta {
        NominalIndividualMeta {
            individual: name.into(),
            proxies: vec![proxy.into()],
            assertions: marker
                .map(|name| vec![Concept::Name(name.into())])
                .unwrap_or_default(),
            assertion_markers: marker.map(|name| vec![name.into()]).unwrap_or_default(),
        }
    }

    #[test]
    fn complete_typed_abox_installs_numeric_roots_edges_and_negative_guard() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput {
            concepts: vec!["A".into(), "B".into()],
            roles: Vec::new(),
            clauses: vec![HtClause {
                body: vec![HAtom::Concept {
                    neg: false,
                    c: 0,
                    t: 0,
                }],
                head: vec![HAtom::Concept {
                    neg: false,
                    c: 1,
                    t: 0,
                }],
            }],
            ..TInput::default()
        };
        let role = NominalRoleAssertionMeta {
            role: "r".into(),
            source: "a".into(),
            target: "b".into(),
        };
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                individual("a", "__nom__a", Some("A")),
                individual("b", "__nom__b", Some("B")),
            ],
            same: Vec::new(),
            different: vec![("a".into(), "b".into())],
            role_assertions: vec![role.clone()],
            negative_role_assertions: vec![role],
            unsupported: Vec::new(),
            rule_domain_individuals: Vec::new(),
        };

        assert!(install_nominal_abox(&mut tin, &meta));
        assert!(tin.native_abox.complete);
        assert_eq!(tin.native_abox.individuals.len(), 2);
        assert_eq!(tin.native_abox.different, vec![(0, 1)]);
        assert_eq!(tin.native_abox.role_assertions, vec![(0, 0, 1)]);
        assert_eq!(tin.native_abox.negative_role_assertions, vec![(0, 0, 1)]);
        assert_eq!(tin.nominals.len(), 2);
        assert_eq!(tin.roles, vec!["r"]);
        assert!(matches!(
            tin.clauses.last(),
            Some(HtClause { body, head })
                if head.is_empty()
                    && matches!(
                        body.as_slice(),
                        [
                            HAtom::Concept { neg: false, c: 2, t: 0 },
                            HAtom::Role { r: 0, s: 0, t: 1 },
                            HAtom::Concept { neg: false, c: 3, t: 1 }
                        ]
                    )
        ));
    }

    #[test]
    fn same_individual_component_uses_one_root_and_remaps_edges() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput {
            concepts: vec!["A".into(), "B".into()],
            ..TInput::default()
        };
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                individual("a", "__nom__a", Some("A")),
                individual("alias", "__nom__alias", Some("B")),
                individual("target", "__nom__target", None),
            ],
            same: vec![("a".into(), "alias".into())],
            different: vec![("alias".into(), "target".into())],
            role_assertions: vec![NominalRoleAssertionMeta {
                role: "r".into(),
                source: "alias".into(),
                target: "target".into(),
            }],
            ..NominalAboxMeta::default()
        };

        assert!(install_nominal_abox_with_same(&mut tin, &meta, true));
        assert_eq!(tin.native_abox.individuals.len(), 2);
        assert_eq!(tin.native_abox.individuals[0].proxies.len(), 2);
        assert_eq!(tin.native_abox.individuals[0].assertions, vec![0, 1]);
        assert_eq!(tin.native_abox.different, vec![(0, 1)]);
        assert_eq!(tin.native_abox.role_assertions, vec![(0, 0, 1)]);
    }

    #[test]
    fn same_individual_premerge_installs_the_quotient_and_renames_nominals() {
        let _test_env = crate::test_env::write();
        use crate::json_io::{SourceAxiomKind, SourceAxiomMeta};
        let mut tin = TInput {
            concepts: vec!["A".into(), "B".into(), "Q".into()],
            source_axioms: vec![SourceAxiomMeta {
                kind: SourceAxiomKind::Equivalent,
                left: Concept::Name("Q".into()),
                right: Concept::Exists(
                    crate::frontend::syntax::Role::Name("r".into()),
                    Box::new(Concept::Nominal("alias".into())),
                ),
            }],
            ..TInput::default()
        };
        let mut alias = individual("alias", "__nom__alias", Some("B"));
        alias.assertions.push(Concept::Nominal("c".into()));
        alias.assertion_markers.push("__nom__c".into());
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                individual("a", "__nom__a", Some("A")),
                alias,
                individual("c", "__nom__c", Some("A")),
                individual("target", "__nom__target", None),
            ],
            // A chain a = alias = c in an order that roots it at `c` first.
            same: vec![("c".into(), "alias".into()), ("alias".into(), "a".into())],
            different: vec![("alias".into(), "target".into()), ("a".into(), "target".into())],
            role_assertions: vec![
                NominalRoleAssertionMeta { role: "r".into(), source: "alias".into(), target: "target".into() },
                NominalRoleAssertionMeta { role: "r".into(), source: "c".into(), target: "target".into() },
                NominalRoleAssertionMeta { role: "s".into(), source: "a".into(), target: "c".into() },
            ],
            ..NominalAboxMeta::default()
        };

        assert!(install_nominal_abox_with_same(&mut tin, &meta, true));
        let q = &tin.nominal_abox;
        assert!(q.same.is_empty());
        assert_eq!(q.individuals.len(), 2);
        assert_eq!(q.individuals[0].individual, "a");
        assert_eq!(q.individuals[0].proxies, vec!["__nom__a", "__nom__alias", "__nom__c"]);
        // A from a and c is kept once; the nested nominal {c} becomes {a}.
        assert_eq!(q.individuals[0].assertions,
            vec![Concept::Name("A".into()), Concept::Name("B".into()), Concept::Nominal("a".into())]);
        assert_eq!(q.individuals[0].assertion_markers.len(), 3);
        assert_eq!(q.different, vec![("a".to_string(), "target".to_string())]);
        assert_eq!(q.role_assertions.len(), 2);
        assert_eq!(q.role_assertions[1].source, "a");
        assert_eq!(q.role_assertions[1].target, "a");
        assert_eq!(tin.source_axioms[0].right, Concept::Exists(
            crate::frontend::syntax::Role::Name("r".into()),
            Box::new(Concept::Nominal("a".into()))));
        assert_eq!(tin.native_abox.individuals.len(), 2);
        assert_eq!(tin.native_abox.individuals[0].proxies.len(), 3);
        assert_eq!(tin.native_abox.different, vec![(0, 1)]);
        assert_eq!(tin.native_abox.role_assertions, vec![(0, 0, 1), (1, 0, 0)]);
    }

    #[test]
    fn same_individual_premerge_turns_a_merged_difference_into_a_self_pair() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput { concepts: vec!["A".into()], ..TInput::default() };
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                individual("a", "__nom__a", Some("A")),
                individual("b", "__nom__b", None),
            ],
            same: vec![("a".into(), "b".into())],
            different: vec![("b".into(), "a".into())],
            ..NominalAboxMeta::default()
        };
        assert!(install_nominal_abox_with_same(&mut tin, &meta, true));
        assert_eq!(tin.nominal_abox.different, vec![("a".to_string(), "a".to_string())]);
        assert_eq!(tin.native_abox.different, vec![(0, 0)]);
    }

    #[test]
    fn same_individual_premerge_failure_restores_the_source_payload() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput { concepts: vec!["A".into()], ..TInput::default() };
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                individual("a", "__nom__a", Some("A")),
                individual("b", "__nom__b", Some("__generated_marker")),
            ],
            same: vec![("a".into(), "b".into())],
            ..NominalAboxMeta::default()
        };
        assert!(!install_nominal_abox_with_same(&mut tin, &meta, true));
        assert_eq!(tin.nominal_abox, meta);
        assert!(tin.native_abox.is_empty());
    }

    #[test]
    fn empty_internal_individual_name_is_valid_when_proxy_is_resolved() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput::default();
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![individual("", "__nom__", Some("OnlyAbox"))],
            ..NominalAboxMeta::default()
        };

        assert!(install_nominal_abox(&mut tin, &meta));
        assert!(tin.native_abox.complete);
        assert_eq!(tin.native_abox.individuals.len(), 1);
        assert_eq!(tin.native_abox.individuals[0].assertions.len(), 1);
        assert_eq!(tin.nominals.len(), 1);
    }

    #[test]
    fn same_individual_is_rejected_by_default_without_partial_install() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput {
            concepts: vec!["A".into()],
            ..TInput::default()
        };
        let before = tin.clone();
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                individual("a", "__nom__a", Some("A")),
                individual("alias", "__nom__alias", None),
            ],
            same: vec![("a".into(), "alias".into())],
            ..NominalAboxMeta::default()
        };

        assert!(!install_nominal_abox(&mut tin, &meta));
        assert_eq!(tin.concepts, before.concepts);
        assert_eq!(tin.roles, before.roles);
        assert_eq!(tin.clauses, before.clauses);
        assert_eq!(tin.nominals, before.nominals);
        assert_eq!(tin.native_abox, before.native_abox);
        assert_eq!(tin.fenced.len(), 1);
        assert_eq!(tin.fenced[0].reason, "incomplete-nominal-abox");
        assert!(tin.fenced[0].detail.contains("SameIndividual"));
    }

    #[test]
    fn failed_install_rolls_back_every_semantic_vector_and_adds_only_a_fence() {
        let _test_env = crate::test_env::write();
        let sentinel = HtClause {
            body: Vec::new(),
            head: vec![HAtom::Concept {
                neg: false,
                c: 0,
                t: 0,
            }],
        };
        let mut tin = TInput {
            concepts: vec!["A".into(), "__nom__existing".into()],
            roles: vec!["r".into()],
            clauses: vec![sentinel],
            nominals: vec![1],
            native_abox: NativeAboxJson {
                complete: true,
                individuals: vec![NativeIndividualJson {
                    proxies: vec![1],
                    assertions: Vec::new(),
                    rule_non_bindable: false,
                }],
                ..NativeAboxJson::default()
            },
            ..TInput::default()
        };
        let before_concepts = tin.concepts.clone();
        let before_roles = tin.roles.clone();
        let before_nominals = tin.nominals.clone();
        let before_clause_count = tin.clauses.len();
        let before_native = tin.native_abox.clone();
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![individual("a", "__nom__new", Some("__missing_marker"))],
            ..NominalAboxMeta::default()
        };

        assert!(!install_nominal_abox(&mut tin, &meta));
        assert_eq!(tin.concepts, before_concepts);
        assert_eq!(tin.roles, before_roles);
        assert_eq!(tin.nominals, before_nominals);
        assert_eq!(tin.clauses.len(), before_clause_count);
        assert_eq!(tin.native_abox, before_native);
        assert_eq!(tin.fenced.len(), 1);
        assert_eq!(tin.fenced[0].reason, "incomplete-nominal-abox");
    }

    #[test]
    fn duplicate_proxy_ownership_fails_closed_without_partial_install() {
        let _test_env = crate::test_env::write();
        let mut tin = TInput::default();
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                individual("a", "__nom__shared", None),
                individual("b", "__nom__shared", None),
            ],
            ..NominalAboxMeta::default()
        };
        assert!(!install_nominal_abox(&mut tin, &meta));
        assert!(tin.concepts.is_empty());
        assert!(tin.nominals.is_empty());
        assert!(tin.native_abox.is_empty());
        assert_eq!(tin.fenced[0].reason, "incomplete-nominal-abox");
    }
}

// ---------------------------------------------------------------------------
// KM_HT_EMELIM: complementary-definer excluded-middle elimination (B ≡ ¬A)
// ---------------------------------------------------------------------------
/// If `atoms` are ALL positive concept atoms over a single variable, return
/// their concept ids; else None.
fn pos_concepts(atoms: &[HAtom]) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    let mut var: Option<usize> = None;
    for a in atoms {
        match a {
            HAtom::Concept { neg: false, c, t } => {
                match var {
                    None => var = Some(*t),
                    Some(v) if v != *t => return None,
                    _ => {}
                }
                out.push(*c);
            }
            _ => return None,
        }
    }
    Some(out)
}

fn sub_atom(a: &HAtom, sub: &HashMap<usize, usize>) -> HAtom {
    if let HAtom::Concept { neg, c, t } = a {
        if let Some(&k) = sub.get(c) {
            return HAtom::Concept {
                neg: !*neg,
                c: k,
                t: *t,
            };
        }
    }
    a.clone()
}

/// Fold a complementary definer pair `B ≡ ¬A` (`⊤ → A ∨ B` and `A ∧ B → ⊥`)
/// into one concept: drop both clauses and replace `B` by `¬A` everywhere else.
///
/// The worker matches a body literal against node labels by sign, so a body
/// literal `¬A(t)` fires only on an explicit `¬A` label, and nothing derives
/// `¬A` from the failure of `A` once `⊤ → A ∨ B` is gone. A substituted body
/// occurrence `B(t)` therefore becomes the positive head literal `A(t)`
/// instead: `B ∧ Body → H` and `Body → A ∨ H` are the same clause under
/// `B ≡ ¬A`, and the second has the positive-body shape the hypertableau
/// decides completely. Head occurrences become `¬A(t)`, an ordinary clash
/// constraint against `A(t)`. Every clause of the output is then equivalent to
/// its source clause (with `B := ¬A`), and the dropped pair is valid under that
/// definition, so the fold preserves every model and every subsumption
/// (docs/HYBRID-CB-HT.md, "Complementary-definer elimination"). Only an
/// internal definer is eliminated: a queried class must keep its own id.
pub fn elim_complements(ht: Vec<HtClause>, con_names: &[String]) -> (Vec<HtClause>, usize) {
    use std::collections::HashSet;
    // `em` keeps INSERTION order (Python dict) — order decides which substitution
    // wins under the chain-free `used` guard, so it must not be sorted.
    let mut em: Vec<(usize, usize)> = Vec::new();
    let mut em_seen: HashSet<(usize, usize)> = HashSet::new();
    let mut dj: HashSet<(usize, usize)> = HashSet::new();
    let mut protected: HashSet<usize> = HashSet::new();
    // Concepts that appear in the body of a clause with a NON-EMPTY head, i.e. a
    // concept that drives a forward consequence. For a complementary pair B≡¬A,
    // both A and B are only ever *derived* through the excluded-middle ⊤⊑A∨B (or a
    // clash); dropping that disjunction (what folding does) therefore loses any
    // consequence keyed on the dropped side. BUT if that side is *independently*
    // derivable — it is the sole atom of some Horn head `X ⊑ B` (or `⊤ ⊑ B`) — then
    // its consequence still fires without the disjunction, so folding stays
    // complete. So a pair is unsafe to fold only when a member BOTH drives a
    // consequence (`body_drives`) AND is not Horn-derivable (`head_horn`). This is
    // the completeness fix for the live ∀+⊔ family: it keeps 5303's
    // `¬Q ⊑ ∃hasComponentPart.Q17` pair unfolded (¬Q is only born of the excluded
    // middle) while still folding the disjunction-family onts whose folded side is
    // Horn-derivable (12141/541/9024), which EMELIM legitimately classifies clean.
    let mut body_drives: HashSet<usize> = HashSet::new();
    let mut head_horn: HashSet<usize> = HashSet::new();
    let pair = |v: &[usize]| -> (usize, usize) {
        let (a, b) = (v[0], v[1]);
        if a <= b {
            (a, b)
        } else {
            (b, a)
        }
    };
    for c in &ht {
        let head_nonempty = !c.head.is_empty();
        for a in c.body.iter().chain(c.head.iter()) {
            if let HAtom::Exist { c: fc, .. } = a {
                protected.insert(*fc);
            }
        }
        if head_nonempty {
            for a in &c.body {
                if let HAtom::Concept { c: bc, .. } = a {
                    body_drives.insert(*bc);
                }
            }
        }
        // Horn-derivable: the concept is the single atom of this clause's head.
        if c.head.len() == 1 {
            if let HAtom::Concept { c: hc, .. } = c.head[0] {
                head_horn.insert(hc);
            }
        }
        if c.body.is_empty() {
            if let Some(h) = pos_concepts(&c.head) {
                if h.len() == 2 && h[0] != h[1] {
                    let p = pair(&h);
                    if em_seen.insert(p) {
                        em.push(p);
                    }
                }
            }
        }
        if c.head.is_empty() {
            if let Some(b) = pos_concepts(&c.body) {
                if b.len() == 2 && b[0] != b[1] {
                    dj.insert(pair(&b));
                }
            }
        }
    }
    let pairs: Vec<(usize, usize)> = em.into_iter().filter(|p| dj.contains(p)).collect();
    if pairs.is_empty() {
        return (ht, 0);
    }
    let internal = |i: usize| -> bool { is_internal(&con_names[i]) };
    let mut sub: HashMap<usize, usize> = HashMap::new();
    let mut used: HashSet<usize> = HashSet::new();
    for p in pairs {
        let (a, b) = p; // canonical a<=b == Python sorted(p) -> (a,b)
        if !crate::routing::ground_rule_zero_rules_mode()
            && (con_names.get(a).is_some_and(|n| {
                n == crate::frontend::sorts::DATA_SORT || n.starts_with("__dt__")
            }) || con_names.get(b).is_some_and(|n| {
                n == crate::frontend::sorts::DATA_SORT || n.starts_with("__dt__")
            }))
        {
            continue;
        }
                        // Completeness: keep the excluded-middle ⊤⊑A∨B unfolded if a side both
                        // drives a consequence and is NOT independently (Horn) derivable — then
                        // dropping the disjunction would silence that consequence. A consequence
                        // whose side is Horn-derivable survives the drop, so that pair still folds.
        let unsafe_a = body_drives.contains(&a) && !head_horn.contains(&a);
        let unsafe_b = body_drives.contains(&b) && !head_horn.contains(&b);
        if unsafe_a || unsafe_b {
            continue;
        }
        let (elim, keep) = if internal(b) && !internal(a) {
            (b, a)
        } else if internal(a) && !internal(b) {
            (a, b)
        } else {
            (b, a) // both internal/named: drop the larger id (b, since a<=b)
        };
        if protected.contains(&elim) || !internal(elim) {
            continue;
        }
        if used.contains(&elim) || used.contains(&keep) {
            continue;
        }
        sub.insert(elim, keep);
        used.insert(elim);
        used.insert(keep);
    }
    if sub.is_empty() {
        return (ht, 0);
    }
    let elim_pairs: HashSet<(usize, usize)> = sub
        .iter()
        .map(|(&e, &k)| if e <= k { (e, k) } else { (k, e) })
        .collect();
    let mut out: Vec<HtClause> = Vec::new();
    for c in &ht {
        if c.body.is_empty() {
            if let Some(h) = pos_concepts(&c.head) {
                if h.len() == 2 && elim_pairs.contains(&pair(&h)) {
                    continue;
                }
            }
        }
        if c.head.is_empty() {
            if let Some(b) = pos_concepts(&c.body) {
                if b.len() == 2 && elim_pairs.contains(&pair(&b)) {
                    continue;
                }
            }
        }
        let mut body: Vec<HAtom> = Vec::with_capacity(c.body.len());
        let mut head: Vec<HAtom> = c.head.iter().map(|a| sub_atom(a, &sub)).collect();
        for a in &c.body {
            match sub_atom(a, &sub) {
                // `B(t)` in the body, `B ≡ ¬A`: move it to the head as `A(t)`.
                HAtom::Concept { neg: true, c: k, t } if matches!(a,
                    HAtom::Concept { neg: false, c, .. } if sub.contains_key(c)) =>
                {
                    let moved = HAtom::Concept { neg: false, c: k, t };
                    if !head.contains(&moved) {
                        head.push(moved);
                    }
                }
                other => {
                    if !body.contains(&other) {
                        body.push(other);
                    }
                }
            }
        }
        // `A(t)` on both sides is a tautology (the source clause had `A ∧ B`
        // in its body, which the dropped disjointness clause already refutes).
        if body.iter().any(|a| head.contains(a)) {
            continue;
        }
        // A moved literal must stay range-restricted: its variable is the
        // clause centre or occurs in the remaining body. Otherwise keep the
        // source clause set unchanged.
        let bound = |v: usize| {
            v == 0 || body.iter().any(|a| match a {
                HAtom::Concept { t, .. } => *t == v,
                HAtom::Role { s, t, .. } | HAtom::Eq { s, t } => *s == v || *t == v,
                HAtom::Exist { t, .. } => *t == v,
            })
        };
        if head.iter().any(|a| matches!(a, HAtom::Concept { t, .. } if !bound(*t))) {
            return (ht, 0);
        }
        out.push(HtClause { body, head });
    }
    let n = sub.len();
    (out, n)
}

#[cfg(test)]
mod trigger_absorb_tests {
    use super::*;

    /// `Two ⊑ Has`, `No ≡ ¬Has`, `AtMostOne ≡ ¬Two` through the internal
    /// complements `Q3`, `Q4`. Folding `Q4 := ¬Two` must not leave the body
    /// literal `¬Two` (which fires only on an explicit `¬Two` label, so the
    /// worker would miss `No ⊑ AtMostOne`); it becomes the head literal `Two`.
    #[test]
    fn complementary_definer_fold_moves_body_occurrences_to_the_head() {
        let _test_env = crate::test_env::write();
        let names: Vec<String> = ["Has", "Two", "No", "AtMostOne", "Q_3", "Q_4", "T2"]
            .iter().map(|s| s.to_string()).collect();
        let (has, two, no, amo, q3, q4, t2) = (0, 1, 2, 3, 4, 5, 6);
        let c = |c: usize| HAtom::Concept { neg: false, c, t: 0 };
        let n = |c: usize| HAtom::Concept { neg: true, c, t: 0 };
        let cl = |body: Vec<HAtom>, head: Vec<HAtom>| HtClause { body, head };
        let ht = vec![
            cl(vec![c(two)], vec![c(has)]),
            cl(vec![c(t2)], vec![c(two)]),
            cl(vec![c(has), c(q3)], vec![]),
            cl(vec![], vec![c(has), c(q3)]),
            cl(vec![c(no)], vec![c(q3)]),
            cl(vec![c(q3)], vec![c(no)]),
            cl(vec![c(q4), c(two)], vec![]),
            cl(vec![], vec![c(q4), c(two)]),
            cl(vec![c(amo)], vec![c(q4)]),
            cl(vec![c(q4)], vec![c(amo)]),
        ];
        let (out, folded) = elim_complements(ht, &names);
        assert_eq!(folded, 2);
        assert!(out.iter().all(|clause| clause.body.iter()
            .all(|a| !matches!(a, HAtom::Concept { neg: true, .. }))));
        assert!(out.iter().all(|clause| clause.body.iter().chain(&clause.head)
            .all(|a| !matches!(a, HAtom::Concept { c, .. } if *c == q3 || *c == q4))));
        assert!(out.contains(&cl(vec![], vec![c(no), c(has)])));
        assert!(out.contains(&cl(vec![], vec![c(amo), c(two)])));
        assert!(out.contains(&cl(vec![c(no)], vec![n(has)])));
        assert!(out.contains(&cl(vec![c(amo)], vec![n(two)])));
    }

    /// A queried (named) class keeps its id: the classifier tests `{X, ¬B}`
    /// against it, so eliminating it would drop every subsumption into `B`.
    #[test]
    fn complementary_definer_fold_never_eliminates_a_named_class() {
        let _test_env = crate::test_env::write();
        let names: Vec<String> = ["A", "B"].iter().map(|s| s.to_string()).collect();
        let c = |c: usize| HAtom::Concept { neg: false, c, t: 0 };
        let ht = vec![
            HtClause { body: vec![c(0), c(1)], head: vec![] },
            HtClause { body: vec![], head: vec![c(0), c(1)] },
        ];
        let (out, folded) = elim_complements(ht.clone(), &names);
        assert_eq!(folded, 0);
        assert_eq!(out, ht);
    }

    #[test]
    fn is_internal_excludes_markers_and_builtins_but_keeps_colon_localname_classes() {
        let _test_env = crate::test_env::write();
        // Frontend synthetic markers stay internal, including `__dt__` names
        // whose serialized literals or full IRIs contain `#` or `/`.
        for marker in [
            "Q_5",
            "__trans__R__C",
            "aux_1",
            "def_2",
            "__dt__val__\"1/3\"^^owl:rational",
            "__dt__c__DatatypeRestriction(<http://www.w3.org/2002/07/owl#real> xsd:minInclusive \"0\"^^xsd:integer)",
        ] {
            assert!(is_internal(marker), "{marker} should be internal");
        }
        // Builtin OWL/RDF/RDFS/XSD/XML vocabulary in CURIE form stays internal.
        for builtin in [
            "owl:Thing",
            "rdfs:Literal",
            "rdf:type",
            "xsd:integer",
            "xml:lang",
        ] {
            assert!(is_internal(builtin), "{builtin} should be internal");
        }
        // Bottom is handled by `is_bottom`, not `is_internal` — behaviour
        // preserved from the pre-fix predicate.
        assert!(!is_internal("owl:Nothing"));
        assert!(!is_internal("Nothing"));

        // Ordinary named classes are not internal.
        assert!(!is_internal("http://example.org/onto#Foo"));
        assert!(!is_internal("Foo"));

        // Regression: a REAL named class whose localname legitimately contains a
        // colon must NOT be dropped from the classification universe. The old
        // `s.contains(':')` heuristic silently excluded these, emitting no
        // subsumption for them and flagging neither unsound nor incomplete.
        assert!(
            !is_internal("http://example.org/onto#Part:Whole"),
            "colon-bearing fragment class must be kept"
        );
        assert!(
            !is_internal("urn:example:Foo"),
            "URN class IRI must be kept"
        );
        assert!(
            !is_internal("myprefix:MyClass"),
            "non-reserved CURIE class must be kept"
        );
        // Legal user IRIs whose local part or path contains `/__`, `/Nothing`,
        // `/owl:Thing`, `/def_`, `/aux_`, `/Q_` are user classes, never internal
        // or owl:Nothing.
        for user in [
            "a/__Foo",
            "a/__dt__Bar",
            "a/def_1",
            "a/aux_1",
            "a/Q_1",
            "a/Nothing",
            "a/owl:Thing",
            "http://ex.org/a5#__Foo",
            "http://ex.org/a5#Nothing",
            "http://ex.org/__path/Foo",
        ] {
            assert!(!is_internal(user), "{user} must remain a user class");
            assert!(!is_bottom(user), "{user} must not be treated as owl:Nothing");
        }
        assert!(is_bottom("owl:Nothing"));
        assert!(is_bottom("http://www.w3.org/2002/07/owl#Nothing"));
        assert!(is_bottom("\u{22A5}"));
        assert!(!is_bottom("Nothing"));
    }

    #[test]
    fn convert_preserves_rbox_domain_range_provenance() {
        let _test_env = crate::test_env::write();
        let rbox = vec![
            vec!["domain".into(), "r".into(), "D".into()],
            vec!["range".into(), "r".into(), "E".into()],
        ];
        let named = std::collections::HashSet::from(["D".to_string(), "E".to_string()]);
        let tin = convert(&[], Some(&rbox), &named, &[], &[], &[], false, &[], false);
        let role = tin.roles.iter().position(|name| name == "r").unwrap();
        let domain = tin.concepts.iter().position(|name| name == "D").unwrap();
        let range = tin.concepts.iter().position(|name| name == "E").unwrap();

        assert_eq!(tin.role_domains, vec![(role, domain)]);
        assert_eq!(tin.role_ranges, vec![(role, range)]);
    }

    #[test]
    fn signed_literals_move_to_trigger_orientation() {
        let _test_env = crate::test_env::write();
        let input = vec![HtClause {
            body: vec![
                HAtom::Concept {
                    neg: true,
                    c: 0,
                    t: 0,
                },
                HAtom::Concept {
                    neg: false,
                    c: 1,
                    t: 0,
                },
            ],
            head: vec![
                HAtom::Concept {
                    neg: true,
                    c: 2,
                    t: 0,
                },
                HAtom::Concept {
                    neg: false,
                    c: 3,
                    t: 0,
                },
            ],
        }];
        let (out, moved, dropped) = normalize_signed_trigger_clauses(input, &[], &Vec::new());
        assert_eq!(moved, 2);
        assert_eq!(dropped, 0);
        assert_eq!(out.len(), 1);
        assert!(out[0].body.contains(&HAtom::Concept {
            neg: false,
            c: 2,
            t: 0
        }));
        assert!(out[0].head.contains(&HAtom::Concept {
            neg: false,
            c: 0,
            t: 0
        }));
    }

    #[test]
    fn rule_abox_seeds_survive_the_inverse_fence() {
        let _test_env = crate::test_env::write();
        // Regression: threading the rbox into the rules-consistency conversion
        // armed the SHOI classification fence, which cleared the ABox nominal
        // seeds and left the consistency tableau rootless (2669/15516 lost
        // their 0.17 s inconsistent verdict). The seeds must survive an
        // inverse-declaring rbox whenever the rule machinery is active.
        let (clauses, rules, named) = rule_kb(true);
        let rbox = vec![vec!["inverse".into(), "partOf".into(), "hasPart".into()]];
        let tin = convert(
            &clauses,
            Some(&rbox),
            &named,
            &[],
            &[],
            &[],
            false,
            &rules,
            true,
        );
        assert!(
            !tin.nominals.is_empty(),
            "ABox seeds must survive the nominal+inverse fence on the rules route"
        );
        assert!(
            !tin.fenced
                .iter()
                .any(|f| f.reason.contains("nominal+inverse")),
            "the classification fence must not fire on rule-seeded nominals"
        );
        assert!(!rules_verdict(&tin), "rule-induced clash must be detected");
    }

    #[test]
    fn consistent_rule_ontology_reports_consistent() {
        let _test_env = crate::test_env::write();
        // The fall-through case: a satisfiable DL-safe rule ontology must get
        // a "consistent" verdict so classify proceeds to normal taxonomy work.
        let (clauses, rules, named) = rule_kb(false);
        let rbox = vec![vec!["inverse".into(), "partOf".into(), "hasPart".into()]];
        let tin = convert(
            &clauses,
            Some(&rbox),
            &named,
            &[],
            &[],
            &[],
            false,
            &rules,
            true,
        );
        assert!(!tin.nominals.is_empty());
        assert!(rules_verdict(&tin));
    }

    #[test]
    fn classification_nominals_stay_fenced_with_inverse() {
        let _test_env = crate::test_env::write();
        // Without active rules the SHOI fence must keep clearing nominals:
        // the fast-Ht classification path has no sound nominal+inverse
        // completion, and that contract is unchanged by the rules fix.
        use crate::json_io::{JAtom, JTerm};
        let clauses = vec![crate::json_io::JClause {
            body: vec![JAtom::Concept {
                concept: "__nom__a".into(),
                term: JTerm::Var { name: "X".into() },
            }],
            head: vec![JAtom::Concept {
                concept: "A".into(),
                term: JTerm::Var { name: "X".into() },
            }],
        }];
        let rbox = vec![vec!["inverse".into(), "partOf".into(), "hasPart".into()]];
        let named = std::collections::HashSet::from(["A".to_string()]);
        let tin = convert(
            &clauses,
            Some(&rbox),
            &named,
            &[],
            &[],
            &[],
            false,
            &[],
            true,
        );
        assert!(tin.nominals.is_empty());
        assert!(tin
            .fenced
            .iter()
            .any(|f| f.reason == "nominal+inverse(SHOI/SHOIQ)"));
    }

    #[test]
    fn separated_inverse_cardinality_keeps_exact_rbox_and_card_defs() {
        let _test_env = crate::test_env::write();
        use crate::json_io::{CardMeta, JAtom, JClause, JTerm};
        let variable = || JTerm::Var { name: "x".into() };
        let clauses = vec![JClause {
            body: vec![JAtom::Concept {
                concept: "__nom__a".into(),
                term: variable(),
            }],
            head: vec![JAtom::Concept {
                concept: "A".into(),
                term: variable(),
            }],
        }];
        let rbox = vec![
            vec!["inverse".into(), "i".into(), "j".into()],
            vec!["subrole".into(), "i".into(), "k".into()],
            vec!["transitive".into(), "k".into()],
            vec!["domain".into(), "i".into(), "D".into()],
            vec!["range".into(), "j".into(), "E".into()],
        ];
        let cards = vec![CardMeta {
            marker: "Q_card".into(),
            min: false,
            n: 2,
            role: "p".into(),
            filler: "C".into(),
        }];
        let named = std::collections::HashSet::from([
            "A".to_string(),
            "C".to_string(),
            "D".to_string(),
            "E".to_string(),
        ]);
        let tin = convert(
            &clauses,
            Some(&rbox),
            &named,
            &cards,
            &[],
            &[],
            true,
            &[],
            false,
        );

        assert!(tin.inverse_cardinality_role_separable);
        assert!(tin.inverse, "the inverse flag must remain live");
        assert_eq!(tin.card_defs.len(), 1);
        assert!(!tin.nominals.is_empty(), "the SHOQ o-rule must remain live");
        assert!(
            tin.fenced.is_empty(),
            "certified composition must be routable"
        );

        let i = tin.roles.iter().position(|role| role == "i").unwrap();
        let j = tin.roles.iter().position(|role| role == "j").unwrap();
        let has_inverse_clause = |from: usize, to: usize| {
            tin.clauses.iter().any(|clause| {
                matches!(
                    (clause.body.as_slice(), clause.head.as_slice()),
                    (
                        [HAtom::Role { r, s: 0, t: 1 }],
                        [HAtom::Role { r: head_r, s: 1, t: 0 }]
                    ) if *r == from && *head_r == to
                )
            })
        };
        assert!(has_inverse_clause(i, j));
        assert!(has_inverse_clause(j, i));
        assert_eq!(tin.role_domains.len(), 1, "domain provenance remains exact");
        assert_eq!(tin.role_ranges.len(), 1, "range provenance remains exact");
    }

    #[test]
    fn normalized_inverse_cardinality_certificate_fails_closed() {
        let _test_env = crate::test_env::write();
        use crate::json_io::CardMeta;
        let cards = vec![CardMeta {
            marker: "Q_card".into(),
            min: false,
            n: 1,
            role: "p".into(),
            filler: "C".into(),
        }];
        let cases = vec![
            vec![vec!["inverse".into(), "p".into(), "j".into()]],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["subrole".into(), "p".into(), "i".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                // EquivalentObjectProperties(p,i) is serialized as both
                // subrole directions; one dependency edge already suffices.
                vec!["subrole".into(), "p".into(), "i".into()],
                vec!["subrole".into(), "i".into(), "p".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["chain".into(), "p".into(), "r".into(), "s".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["transitive".into(), "p".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["fenced".into(), "inverse-functional".into(), "r".into()],
            ],
        ];
        for rbox in cases {
            assert!(
                !normalized_inverse_cardinality_role_separable(&[], Some(&rbox), &cards),
                "unsafe normalized RBox was certified: {rbox:?}"
            );
        }
        let separated = vec![
            vec!["inverse".into(), "i".into(), "j".into()],
            vec!["domain".into(), "i".into(), "D".into()],
            vec!["range".into(), "j".into(), "E".into()],
        ];
        assert!(normalized_inverse_cardinality_role_separable(
            &[],
            Some(&separated),
            &cards
        ));
        assert!(normalized_inverse_cardinality_role_separable(
            &[le1_over("functional_but_separate")],
            Some(&separated),
            &cards
        ));
        assert!(
            !normalized_inverse_cardinality_role_separable(
                &[le1_over("i")],
                Some(&separated),
                &cards
            ),
            "Eq-head functionality on an inverse role must be detected even without CardMeta"
        );
        assert!(!normalized_inverse_cardinality_role_separable(
            &[inv_bridge()],
            Some(&separated),
            &cards
        ));
    }

    #[test]
    fn clause_retained_fences_and_write_only_universal_super_are_certified() {
        let _test_env = crate::test_env::write();
        use crate::json_io::{CardMeta, JAtom, JClause, JTerm};
        let cards = vec![CardMeta {
            marker: "Q_card".into(),
            min: true,
            n: 2,
            role: "p".into(),
            filler: "C".into(),
        }];
        // ore_ont_7499's RBox shape: named inverse pair, a fenced irreflexivity
        // and complex range on roles the number role never reaches, plus the
        // tautological `u ⊑ owl:topObjectProperty`.
        let retained: Vec<Vec<String>> = vec![
            vec!["inverse".into(), "i".into(), "j".into()],
            vec!["subrole".into(), "u".into(), "owl:topObjectProperty".into()],
            vec!["fenced".into(), "irreflexivity".into(), "v".into()],
            vec![
                "fenced".into(),
                "complex-range".into(),
                "range(w) = union".into(),
            ],
        ];
        // The frontend's write-only bridge clause for the universal super-role.
        let top_bridge = JClause {
            body: vec![JAtom::Role {
                role: "u".into(),
                source: JTerm::Var { name: "x".into() },
                target: JTerm::Var { name: "y".into() },
            }],
            head: vec![JAtom::Role {
                role: "owl:topObjectProperty".into(),
                source: JTerm::Var { name: "x".into() },
                target: JTerm::Var { name: "y".into() },
            }],
        };
        assert!(normalized_inverse_cardinality_role_separable(
            &[top_bridge.clone()],
            Some(&retained),
            &cards
        ));

        // Reading the universal role back (a body occurrence) is a real
        // universal premise and still declines.
        let reads_top = JClause {
            body: vec![JAtom::Role {
                role: "owl:topObjectProperty".into(),
                source: JTerm::Var { name: "x".into() },
                target: JTerm::Var { name: "y".into() },
            }],
            head: vec![JAtom::Concept {
                concept: "D".into(),
                term: JTerm::Var { name: "y".into() },
            }],
        };
        assert!(!normalized_inverse_cardinality_role_separable(
            &[top_bridge, reads_top],
            Some(&retained),
            &cards
        ));

        // The universal role in the SUB position, or any fence reason that is
        // not clause-retained, still fails closed.
        for unsafe_rbox in [
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["subrole".into(), "owl:topObjectProperty".into(), "u".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["fenced".into(), "role-constraint".into(), "v".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["fenced".into(), "role-chain".into(), "v".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec!["fenced".into(), "inverse-role".into(), "v".into()],
            ],
            vec![
                vec!["inverse".into(), "i".into(), "j".into()],
                vec![
                    "fenced".into(),
                    "incomplete-nominal-abox".into(),
                    "v".into(),
                ],
            ],
        ] {
            let unsafe_rbox: Vec<Vec<String>> = unsafe_rbox;
            assert!(
                !normalized_inverse_cardinality_role_separable(&[], Some(&unsafe_rbox), &cards),
                "unsafe normalized RBox was certified: {unsafe_rbox:?}"
            );
        }
    }

    /// A synthetic DL-safe rule KB mirroring the 2669/15516 core: an asserted
    /// `KeyAttr(a)`, a rule `KeyAttr(x) → NonKeyAttr(x)`, and (when `unsat`)
    /// the disjointness `KeyAttr ⊓ NonKeyAttr ⊑ ⊥`.
    fn rule_kb(
        unsat: bool,
    ) -> (
        Vec<crate::json_io::JClause>,
        Vec<crate::json_io::JRule>,
        std::collections::HashSet<String>,
    ) {
        use crate::json_io::{JAtom, JClause, JRule, JRuleAtom, JRuleTerm, JTerm};
        let vx = || JTerm::Var { name: "X".into() };
        let mut clauses = vec![
            // ClassAssertion(KeyAttr a): the ground clause the frontend keeps
            // in the clause set when rules are present.
            JClause {
                body: vec![],
                head: vec![JAtom::Concept {
                    concept: "KeyAttr".into(),
                    term: JTerm::Ind { name: "a".into() },
                }],
            },
            // RoleAssertion(partOf a b) so the seeded graph has a role edge.
            JClause {
                body: vec![],
                head: vec![JAtom::Role {
                    role: "partOf".into(),
                    source: JTerm::Ind { name: "a".into() },
                    target: JTerm::Ind { name: "b".into() },
                }],
            },
        ];
        if unsat {
            clauses.push(JClause {
                body: vec![
                    JAtom::Concept {
                        concept: "KeyAttr".into(),
                        term: vx(),
                    },
                    JAtom::Concept {
                        concept: "NonKeyAttr".into(),
                        term: vx(),
                    },
                ],
                head: vec![],
            });
        }
        let rules = vec![JRule {
            body: vec![JRuleAtom::Class {
                concept: "KeyAttr".into(),
                term: JRuleTerm::Var { name: "x".into() },
            }],
            head: vec![JRuleAtom::Class {
                concept: "NonKeyAttr".into(),
                term: JRuleTerm::Var { name: "x".into() },
            }],
        }];
        let named =
            std::collections::HashSet::from(["KeyAttr".to_string(), "NonKeyAttr".to_string()]);
        (clauses, rules, named)
    }

    /// Run the exact production consistency verdict on a converted TInput:
    /// serialise over the worker wire format and call the same entry the
    /// `KM_RULES_CONSISTENCY` tableau worker uses.
    fn rules_verdict(tin: &TInput) -> bool {
        let wire = serde_json::to_string(tin).expect("serialise TInput");
        let inp: crate::tableau::TInput = serde_json::from_str(&wire).expect("parse TInput");
        let clauses = crate::tableau::clauses_of_tinput(&inp);
        crate::tableau::rules_consistency_verdict(&inp, clauses).expect("consistency verdict")
    }

    #[test]
    fn signed_normalization_drops_tautology() {
        let _test_env = crate::test_env::write();
        let input = vec![HtClause {
            body: vec![HAtom::Concept {
                neg: false,
                c: 0,
                t: 0,
            }],
            head: vec![HAtom::Concept {
                neg: false,
                c: 0,
                t: 0,
            }],
        }];
        let (out, moved, dropped) = normalize_signed_trigger_clauses(input, &[], &Vec::new());
        assert!(out.is_empty());
        assert_eq!(moved, 0);
        assert_eq!(dropped, 1);
    }

    // ---- concept-position inverse (ObjectInverseOf / __inv__) SHIQ fence ----
    // The frontend clausifies inverse roles used inside concept expressions into
    // `__inv__R` bridge clauses (normalise.rs::link_inverse), which never reach the
    // RBox. A number restriction over such a role is SHIQ, but the RBox-only
    // inverse guard cannot see it, so the card transform and the inverse+number
    // fence must key off the `__inv__` roles too, failing closed off the
    // inverse-blind fast Ht.
    use crate::json_io::{CardMeta, JAtom, JClause, JTerm};

    fn vx() -> JTerm {
        JTerm::Var { name: "x".into() }
    }
    fn vy() -> JTerm {
        JTerm::Var { name: "y".into() }
    }
    fn vy2() -> JTerm {
        JTerm::Var { name: "y2".into() }
    }
    /// The link_inverse bridge clause `R(x,y) -> __inv__R(y,x)`.
    fn inv_bridge() -> JClause {
        JClause {
            body: vec![JAtom::Role {
                role: "R".into(),
                source: vx(),
                target: vy(),
            }],
            head: vec![JAtom::Role {
                role: "__inv__R".into(),
                source: vy(),
                target: vx(),
            }],
        }
    }
    /// A `≤1 role.C`-style pigeonhole `role(x,y) ∧ role(x,y2) -> y≈y2` (Eq head,
    /// which sets `number`).
    fn le1_over(role: &str) -> JClause {
        JClause {
            body: vec![
                JAtom::Role {
                    role: role.into(),
                    source: vx(),
                    target: vy(),
                },
                JAtom::Role {
                    role: role.into(),
                    source: vx(),
                    target: vy2(),
                },
            ],
            head: vec![JAtom::Eq {
                left: vy(),
                right: vy2(),
            }],
        }
    }

    #[test]
    fn concept_position_inverse_disables_card_transform() {
        let _test_env = crate::test_env::write();
        // A `≤1` restriction over an inverse role (__inv__R) must NOT be lifted to
        // first-class card_defs: the resulting ont would look inverse-free and
        // reach the inverse-blind card arm. Fail closed → keep the pigeonhole.
        let card = vec![CardMeta {
            marker: "Q_card".into(),
            min: false,
            n: 1,
            role: "__inv__R".into(),
            filler: "C".into(),
        }];
        let named = std::collections::HashSet::new();
        let tin = convert(
            &[inv_bridge()],
            None,
            &named,
            &card,
            &[],
            &[],
            true,
            &[],
            false,
        );
        assert!(
            tin.card_defs.is_empty(),
            "concept-position inverse must fail closed: no first-class card_defs"
        );
    }

    #[test]
    fn plain_role_cardinality_still_uses_card_transform() {
        let _test_env = crate::test_env::write();
        // Control: an inverse-FREE cardinality ont keeps the validated first-class
        // card route (no regression to 9540/7499-style SHQ/SHOQ number onts).
        let card = vec![CardMeta {
            marker: "Q_card".into(),
            min: false,
            n: 1,
            role: "R".into(),
            filler: "C".into(),
        }];
        let filler_intro = JClause {
            body: vec![JAtom::Concept {
                concept: "A".into(),
                term: vx(),
            }],
            head: vec![JAtom::Concept {
                concept: "B".into(),
                term: vx(),
            }],
        };
        let named = std::collections::HashSet::new();
        let tin = convert(
            &[filler_intro],
            None,
            &named,
            &card,
            &[],
            &[],
            true,
            &[],
            false,
        );
        assert!(
            !tin.card_defs.is_empty(),
            "inverse-free cardinality must keep the first-class card_defs route"
        );
        assert!(
            tin.number,
            "CardMeta must set the semantic number feature independently of Eq-clause retention"
        );
    }

    #[test]
    fn exact_cardinality_provenance_comes_only_from_removed_splits() {
        let _test_env = crate::test_env::write();
        let split = JClause {
            body: Vec::new(),
            head: vec![
                JAtom::Concept {
                    concept: "Q_max".into(),
                    term: vx(),
                },
                JAtom::Concept {
                    concept: "Q_min_complement".into(),
                    term: vx(),
                },
            ],
        };
        let malformed_split = JClause {
            body: Vec::new(),
            head: vec![
                JAtom::Concept {
                    concept: "Q_wrong_max".into(),
                    term: vx(),
                },
                JAtom::Concept {
                    concept: "Q_wrong_min".into(),
                    term: vx(),
                },
            ],
        };
        let cards = vec![
            CardMeta {
                marker: "Q_max".into(),
                min: false,
                n: 1,
                role: "R".into(),
                filler: "C".into(),
            },
            CardMeta {
                marker: "Q_min_complement".into(),
                min: true,
                n: 2,
                role: "R".into(),
                filler: "C".into(),
            },
            CardMeta {
                marker: "Q_positive_only_min".into(),
                min: true,
                n: 3,
                role: "S".into(),
                filler: "D".into(),
            },
            CardMeta {
                marker: "Q_wrong_max".into(),
                min: false,
                n: 4,
                role: "R".into(),
                filler: "C".into(),
            },
            CardMeta {
                marker: "Q_wrong_min".into(),
                min: true,
                n: 5,
                role: "different-role".into(),
                filler: "C".into(),
            },
        ];
        let tin = convert(
            &[split, malformed_split],
            None,
            &std::collections::HashSet::new(),
            &cards,
            &[],
            &[],
            true,
            &[],
            false,
        );
        let exact = |marker: &str| {
            let marker_id = tin.concepts.iter().position(|name| name == marker).unwrap();
            tin.card_defs
                .iter()
                .find(|definition| definition.marker == marker_id)
                .unwrap()
                .exact
        };
        assert!(exact("Q_max"));
        assert!(exact("Q_min_complement"));
        assert!(!exact("Q_positive_only_min"));
        assert!(!exact("Q_wrong_max"));
        assert!(!exact("Q_wrong_min"));
        assert_eq!(
            tin.cardinality_exact_pairs,
            [CardinalityExactPairJson {
                maximum: 0,
                minimum: 1,
            }]
        );
        assert!(
            !tin.cardinality_projection_complete,
            "synthetic metadata without the frontend expansion must not certify"
        );
    }

    #[test]
    fn cardinality_projection_requires_the_complete_exact_frontend_family() {
        let _test_env = crate::test_env::write();
        let maximum = CardMeta {
            marker: "Q_max".into(),
            min: false,
            n: 1,
            role: "R".into(),
            filler: "C".into(),
        };
        let minimum = CardMeta {
            marker: "Q_min".into(),
            min: true,
            n: 2,
            role: "R".into(),
            filler: "C".into(),
        };
        let mut clauses = vec![expected_maximum_clause(&maximum).unwrap()];
        for index in 0..minimum.n {
            clauses.push(expected_minimum_role_clause(&minimum, index));
            clauses.push(expected_minimum_filler_clause(&minimum, index));
        }
        clauses.push(expected_minimum_distinct_clause(&minimum, 0, 1));
        clauses.push(JClause {
            body: Vec::new(),
            head: vec![
                JAtom::Concept {
                    concept: maximum.marker.clone(),
                    term: vx(),
                },
                JAtom::Concept {
                    concept: minimum.marker.clone(),
                    term: vx(),
                },
            ],
        });
        clauses.push(JClause {
            body: vec![
                JAtom::Concept {
                    concept: maximum.marker.clone(),
                    term: vx(),
                },
                JAtom::Concept {
                    concept: minimum.marker.clone(),
                    term: vx(),
                },
            ],
            head: Vec::new(),
        });
        let definitions = vec![maximum.clone(), minimum.clone()];
        let converted = convert(
            &clauses,
            None,
            &std::collections::HashSet::new(),
            &definitions,
            &[],
            &[],
            true,
            &[],
            false,
        );
        assert!(converted.cardinality_projection_complete);
        assert_eq!(converted.cardinality_exact_pairs.len(), 1);
        assert_eq!(
            converted
                .direct_projection_source
                .as_ref()
                .expect("the residual clash is directly projected")
                .len(),
            1
        );

        let mut incomplete = clauses;
        incomplete.retain(|clause| clause != &expected_minimum_filler_clause(&minimum, 1));
        let converted = convert(
            &incomplete,
            None,
            &std::collections::HashSet::new(),
            &definitions,
            &[],
            &[],
            true,
            &[],
            false,
        );
        assert!(!converted.cardinality_projection_complete);
    }

    #[test]
    fn cardinality_drop_rejects_a_similar_but_wrong_clause() {
        let _test_env = crate::test_env::write();
        let definition = CardMeta {
            marker: "Q_min".into(),
            min: true,
            n: 1,
            role: "R".into(),
            filler: "C".into(),
        };
        let mut malformed = expected_minimum_role_clause(&definition, 0);
        let JAtom::Role { role, .. } = &mut malformed.head[0] else {
            unreachable!();
        };
        *role = "different-role".into();
        assert!(!card_drop(&malformed, &[definition]));
    }

    #[test]
    fn concept_position_inverse_with_number_arms_the_shiq_fence() {
        let _test_env = crate::test_env::write();
        // __inv__R bridge + a ≤1 Eq-head over it: number is set and the
        // inverse+number(SHIQ) fence must arm even though inverse_pairs is empty.
        let named = std::collections::HashSet::new();
        let tin = convert(
            &[inv_bridge(), le1_over("__inv__R")],
            None,
            &named,
            &[],
            &[],
            &[],
            false,
            &[],
            false,
        );
        assert!(tin.number, "the ≤1 Eq-head must set the number flag");
        assert!(
            !tin.inverse,
            "concept-position inverse is bridge-clause only, so tin.inverse stays false"
        );
        assert!(
            tin.fenced
                .iter()
                .any(|f| f.reason == "inverse+number(SHIQ)"),
            "concept-position inverse + number must arm the SHIQ fence"
        );
    }

    #[test]
    fn plain_number_restriction_is_not_shiq_fenced() {
        let _test_env = crate::test_env::write();
        // Control: inverse-free ALCQ number restrictions must stay unfenced so the
        // sound fast-Ht/card route is not needlessly declined.
        let named = std::collections::HashSet::new();
        let tin = convert(
            &[le1_over("R")],
            None,
            &named,
            &[],
            &[],
            &[],
            false,
            &[],
            false,
        );
        assert!(tin.number);
        assert!(
            !tin.fenced.iter().any(|f| f.reason.contains("SHIQ")),
            "inverse-free number restrictions must not arm the SHIQ fence"
        );
    }
}

#[cfg(test)]
mod rule_clause_tests {
    //! Encoding contract for DL-safe rule → HT clauses (`build_rule_clause`):
    //! SameIndividual atoms fire (body = unification, head = derived equality);
    //! DifferentIndividuals atoms defer the whole rule (no sound distinctness).
    use super::*;

    fn var(n: &str) -> JRuleTerm {
        JRuleTerm::Var {
            name: n.to_string(),
        }
    }
    fn ind(n: &str) -> JRuleTerm {
        JRuleTerm::Ind {
            name: n.to_string(),
        }
    }
    fn class(c: &str, t: JRuleTerm) -> JRuleAtom {
        JRuleAtom::Class {
            concept: c.to_string(),
            term: t,
        }
    }
    fn role(r: &str, s: JRuleTerm, t: JRuleTerm) -> JRuleAtom {
        JRuleAtom::Role {
            role: r.to_string(),
            source: s,
            target: t,
        }
    }
    fn build_all(rule: &JRule) -> Option<(Vec<HtClause>, Vec<String>)> {
        let mut ids = Ids::new();
        let oguard = ids.cid(O_GUARD);
        build_rule_clauses(rule, &mut ids, oguard)
    }
    fn build(rule: &JRule) -> Option<(HtClause, Vec<String>)> {
        let (mut cls, inds) = build_all(rule)?;
        assert_eq!(cls.len(), 1, "expected single-head rule clause");
        Some((cls.pop().unwrap(), inds))
    }

    #[test]
    fn transitivity_recognition_rejects_ground_or_repeated_variable_instances() {
        let _test_env = crate::test_env::write();
        let edge = |left: &str, right: &str| JAtom::Role {
            role: "r".to_owned(), source: JTerm::Var { name: left.to_owned() },
            target: JTerm::Var { name: right.to_owned() },
        };
        let mut clause = JClause { body: vec![edge("x", "y"), edge("y", "z")],
            head: vec![edge("x", "z")] };
        assert!(source_transitive_roles(&[clause.clone()]).contains("r"));
        let mut reordered = clause.clone();
        reordered.body.reverse();
        assert!(source_transitive_roles(&[reordered]).contains("r"),
            "sorting a conjunction must not hide its transitivity axiom");
        if let JAtom::Role { source, .. } = &mut clause.body[1] {
            *source = JTerm::Ind { name: "y".to_owned() };
        }
        assert!(source_transitive_roles(&[clause]).is_empty());
        let repeated = JClause { body: vec![edge("x", "x"), edge("x", "z")],
            head: vec![edge("x", "z")] };
        assert!(source_transitive_roles(&[repeated]).is_empty());
    }

    #[test]
    fn transitive_rule_reduction_requires_every_head_and_exact_join() {
        let _test_env = crate::test_env::write();
        let mut rule = JRule {
            body: vec![role("r", var("x"), var("y")), role("r", var("y"), var("z")),
                JRuleAtom::Diff { left: var("x"), right: var("z") }],
            head: vec![role("r", var("x"), var("z"))],
        };
        let transitive = HashSet::from(["r".to_owned()]);
        assert!(rule_redundant_under_transitivity(&rule, &transitive));
        assert!(!rule_redundant_under_transitivity(&rule, &HashSet::new()));
        rule.head.push(class("Novel", var("x")));
        assert!(!rule_redundant_under_transitivity(&rule, &transitive));
        rule.head.pop();
        rule.body[1] = role("r", var("other"), var("z"));
        assert!(!rule_redundant_under_transitivity(&rule, &transitive));
        rule.head.clear();
        assert!(!rule_redundant_under_transitivity(&rule, &transitive));
    }

    #[test]
    fn body_same_guard_unifies_its_two_terms() {
        let _test_env = crate::test_env::write();
        // Body: r(x,y) ∧ SameAs(x,y); Head: D(x). The guard forces x = y, so the
        // role edge must land on ONE variable (s == t).
        let rule = JRule {
            body: vec![
                role("r", var("x"), var("y")),
                JRuleAtom::Same {
                    left: var("x"),
                    right: var("y"),
                },
            ],
            head: vec![class("D", var("x"))],
        };
        let (cl, _) = build(&rule).expect("SameAs body rule fires");
        let edge = cl
            .body
            .iter()
            .find_map(|a| match a {
                HAtom::Role { s, t, .. } => Some((*s, *t)),
                _ => None,
            })
            .expect("role edge present");
        assert_eq!(
            edge.0, edge.1,
            "SameAs(x,y) must unify the two terms onto one variable"
        );
        // No stray Eq atom in a body-guard-only rule.
        assert!(!cl.body.iter().any(|a| matches!(a, HAtom::Eq { .. })));
        assert!(!cl.head.iter().any(|a| matches!(a, HAtom::Eq { .. })));
    }

    #[test]
    fn head_same_derives_an_equality() {
        let _test_env = crate::test_env::write();
        // Body: C(x) ∧ C(y); Head: SameAs(x,y). x and y stay distinct variables
        // (no body guard); the head concludes the equality as an Eq atom.
        let rule = JRule {
            body: vec![class("C", var("x")), class("C", var("y"))],
            head: vec![JRuleAtom::Same {
                left: var("x"),
                right: var("y"),
            }],
        };
        let (cl, _) = build(&rule).expect("SameAs head rule fires");
        let eq = cl
            .head
            .iter()
            .find_map(|a| match a {
                HAtom::Eq { s, t } => Some((*s, *t)),
                _ => None,
            })
            .expect("head equality present");
        assert_ne!(
            eq.0, eq.1,
            "distinct body variables remain distinct in the derived equality"
        );
    }

    #[test]
    fn different_individuals_atom_defers_the_rule() {
        let _test_env = crate::test_env::write();
        // A Diff guard has no sound fast-Ht encoding, so the whole rule is
        // deferred (dropped, counted). Body and head positions both defer.
        let body_diff = JRule {
            body: vec![
                role("r", var("x"), var("y")),
                JRuleAtom::Diff {
                    left: var("x"),
                    right: var("y"),
                },
            ],
            head: vec![class("D", var("x"))],
        };
        assert!(
            build(&body_diff).is_none(),
            "body DifferentIndividuals defers the rule"
        );

        let head_diff = JRule {
            body: vec![class("C", var("x")), class("C", var("y"))],
            head: vec![JRuleAtom::Diff {
                left: var("x"),
                right: var("y"),
            }],
        };
        assert!(
            build(&head_diff).is_none(),
            "head DifferentIndividuals defers the rule"
        );
    }

    #[test]
    fn same_as_individual_pins_the_shared_variable_to_the_nominal() {
        let _test_env = crate::test_env::write();
        // Body: SameAs(x, a) ∧ C(x); Head: D(x). x is pinned to individual a, so
        // `a` is registered and the shared variable carries the `__nom__a` guard.
        let rule = JRule {
            body: vec![
                JRuleAtom::Same {
                    left: var("x"),
                    right: ind("a"),
                },
                class("C", var("x")),
            ],
            head: vec![class("D", var("x"))],
        };
        let (cl, inds) = build(&rule).expect("SameAs(x,a) rule fires");
        assert!(
            inds.contains(&"a".to_string()),
            "individual a is registered as a nominal node"
        );
        // the C(x), D(x), __nom__a, and __O__ all sit on the same single variable.
        let vars: std::collections::HashSet<usize> = cl
            .body
            .iter()
            .chain(cl.head.iter())
            .filter_map(|a| match a {
                HAtom::Concept { t, .. } => Some(*t),
                _ => None,
            })
            .collect();
        assert_eq!(vars.len(), 1, "x unified with a onto one variable");
    }

    #[test]
    fn pure_class_role_rule_is_unchanged_by_the_union_find() {
        let _test_env = crate::test_env::write();
        // Regression: a rule with no Same/Diff must encode exactly as before —
        // one variable per distinct term, one role edge, an O-guard per variable.
        let rule = JRule {
            body: vec![role("r", var("x"), var("y")), class("C", var("x"))],
            head: vec![class("D", var("y"))],
        };
        let (cl, inds) = build(&rule).expect("pure rule fires");
        assert!(inds.is_empty());
        let edge = cl
            .body
            .iter()
            .find_map(|a| match a {
                HAtom::Role { s, t, .. } => Some((*s, *t)),
                _ => None,
            })
            .expect("role edge present");
        assert_ne!(
            edge.0, edge.1,
            "distinct terms x,y stay distinct without a SameAs guard"
        );
    }

    #[test]
    fn sparse_role_joins_precede_class_and_nominal_guards() {
        let _test_env = crate::test_env::write();
        let rule = JRule {
            body: vec![
                class("C", var("x")),
                class("E", var("y")),
                role("r", var("x"), var("y")),
            ],
            head: vec![class("D", var("x"))],
        };
        let (cl, _) = build(&rule).expect("role-bearing rule");
        assert!(matches!(cl.body.first(), Some(HAtom::Role { .. })));
        assert_eq!(
            cl.body
                .iter()
                .filter(|a| matches!(a, HAtom::Role { .. }))
                .count(),
            1
        );
    }

    #[test]
    fn multi_atom_head_splits_into_separate_horn_clauses() {
        let _test_env = crate::test_env::write();
        // SWRL Head(C(c) ∧ B(c)) must become TWO single-head Horn clauses,
        // NEVER one disjunctive clause Head(C(c) ∨ B(c)).
        let rule = JRule {
            body: vec![class("A", ind("c"))],
            head: vec![class("C", ind("c")), class("B", ind("c"))],
        };
        let (clauses, inds) = build_all(&rule).expect("multi-atom head rule fires");
        assert_eq!(inds, vec!["c".to_string()]);
        assert_eq!(clauses.len(), 2, "each conjunctive head atom gets its own clause");
        assert_eq!(clauses[0].head.len(), 1);
        assert_eq!(clauses[1].head.len(), 1);
        assert_eq!(clauses[0].body, clauses[1].body);
        assert_ne!(clauses[0].head[0], clauses[1].head[0]);
    }
}

#[cfg(test)]
mod empty_grounding_model_tests {
    use super::*;
    #[test]
    fn source_model_preserves_named_graph_without_changing_ordinary_rule_free_conversion() {
        let _test_env = crate::test_env::write();
        let atom = JAtom::Concept { concept: "A".into(), term: JTerm::Ind { name: "a".into() } };
        let positive = JClause { body: vec![], head: vec![atom.clone()] };
        // Normalized TBox contradiction A ⊑ bottom, together with A(a).
        // The frontend does not encode negative class assertions as A(a) → bottom.
        let negative = JClause { body: vec![JAtom::Concept { concept: "A".into(),
            term: JTerm::Var { name: "x".into() } }], head: vec![] };
        let named = std::collections::HashSet::from(["A".to_owned()]);
        let ordinary = convert(&[positive.clone()], None, &named, &[], &[], &[], false, &[], true);
        assert!(ordinary.nominals.is_empty());
        assert!(ordinary.dropped > 0);
        for (clauses, consistent) in [(vec![positive.clone()], true), (vec![positive, negative], false)] {
            let input = convert_rule_model(&clauses, &named, &[], &[], &[], &[]);
            assert_eq!(input.dropped, 0);
            assert_eq!(input.nominals.len(), 1);
            let worker: crate::tableau::TInput = serde_json::from_value(serde_json::to_value(input).unwrap()).unwrap();
            let verdict = crate::tableau::rules_consistency_verdict(&worker, crate::tableau::clauses_of_tinput(&worker)).unwrap();
            assert_eq!(verdict, consistent);
        }
    }

    #[test]
    fn entailed_functional_clauses_closes_role_domain_and_range_through_horn_watchlist() {
        let _test_env = crate::test_env::read();
        // r(x, y) -> A(x), A(x) -> B(x), and B(x) & r(x, y) & r(x, z) -> y = z
        // entails unconditional functionality of r: r(x, y) & r(x, z) -> y = z.
        let mut ht = vec![
            HtClause {
                body: vec![HAtom::Role { r: 0, s: 0, t: 1 }],
                head: vec![HAtom::Concept { neg: false, c: 0, t: 0 }],
            },
            HtClause {
                body: vec![HAtom::Concept { neg: false, c: 0, t: 0 }],
                head: vec![HAtom::Concept { neg: false, c: 1, t: 0 }],
            },
            HtClause {
                body: vec![
                    HAtom::Concept { neg: false, c: 1, t: 0 },
                    HAtom::Role { r: 0, s: 0, t: 1 },
                    HAtom::Role { r: 0, s: 0, t: 2 },
                ],
                head: vec![HAtom::Eq { s: 1, t: 2 }],
            },
        ];
        let added = add_entailed_functional_clauses(&mut ht);
        assert_eq!(added, 1);
        assert!(ht.iter().any(|cl| {
            cl.body.len() == 2
                && cl.body.iter().all(|a| matches!(a, HAtom::Role { r: 0, .. }))
                && matches!(cl.head.as_slice(), [HAtom::Eq { s: 1, t: 2 }])
        }));
    }

    #[test]
    fn shared_suffix_nary_chains_are_not_fenced_as_unknown_rbox() {
        let _test_env = crate::test_env::write();
        let _keep = crate::test_env::EnvVar::set("KM_KEEP_CHAIN_AXIOMS", "1");
        // Two 3-ary chains `a o b o c -> s1` and `d o b o c -> s2` sharing the
        // suffix `b o c` decompose to two distinct fresh `__chain__k` roles.
        let chain_clause = |r1: &str, r2: &str, sup: &str| JClause {
            body: vec![
                JAtom::Role {
                    role: r1.into(),
                    source: JTerm::Var { name: "x".into() },
                    target: JTerm::Var { name: "y".into() },
                },
                JAtom::Role {
                    role: r2.into(),
                    source: JTerm::Var { name: "y".into() },
                    target: JTerm::Var { name: "z".into() },
                },
            ],
            head: vec![JAtom::Role {
                role: sup.into(),
                source: JTerm::Var { name: "x".into() },
                target: JTerm::Var { name: "z".into() },
            }],
        };
        let clauses = vec![
            chain_clause("b", "c", "__chain__1"),
            chain_clause("a", "__chain__1", "s1"),
            chain_clause("b", "c", "__chain__2"),
            chain_clause("d", "__chain__2", "s2"),
        ];
        let rbox = vec![
            vec!["chain-n".into(), "s1".into(), "a".into(), "b".into(), "c".into()],
            vec!["chain-n".into(), "s2".into(), "d".into(), "b".into(), "c".into()],
        ];
        let named = std::collections::HashSet::new();
        let out = convert(&clauses, Some(&rbox), &named, &[], &[], &[], true, &[], false);
        let reasons: Vec<&str> = out.fenced.iter().map(|f| f.reason.as_str()).collect();
        assert!(
            !reasons.iter().any(|&r| r == "unknown-rbox"),
            "shared-suffix n-ary chains should stay unfenced: {reasons:?}"
        );
    }
}
