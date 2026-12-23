//! SROIQ concept / role / axiom syntax (port of `moose.sroiq.syntax`).
//!
//! Concepts derive structural `Eq`/`Hash` so the clausifier's reification cache
//! and `needs_forall_intro` set key on structural equality exactly like Python's
//! frozen dataclasses. `And`/`Or` store a `BTreeSet` of operands to mirror the
//! frozenset (order-independent, de-duplicated) semantics of `mkAnd`/`mkOr`.

use std::collections::BTreeSet;

/// Role expression in a concept position. Port of `RoleName`/`InverseRole`/
/// `UniversalRole`.
#[derive(
    Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub enum Role {
    Name(String),
    Inverse(String),
    Universal,
}

/// SROIQ concept expression. `Ord` is derived for `BTreeSet` membership; its
/// exact order is irrelevant to semantics (only set membership matters).
#[derive(
    Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub enum Concept {
    Name(String),
    Top,
    Bottom,
    Nominal(String),
    Not(Box<Concept>),
    And(BTreeSet<Concept>),
    Or(BTreeSet<Concept>),
    Exists(Role, Box<Concept>),
    Forall(Role, Box<Concept>),
    AtLeast(i64, Role, Box<Concept>),
    AtMost(i64, Role, Box<Concept>),
    HasSelf(Role),
}

/// Port of `mkAnd`: flatten nested `And`, drop `Top`, collapse to `Bottom` if
/// any conjunct is `Bottom`, return the single element when only one remains.
pub fn mk_and<I: IntoIterator<Item = Concept>>(concepts: I) -> Concept {
    let mut flat: BTreeSet<Concept> = BTreeSet::new();
    for c in concepts {
        match c {
            Concept::Top => continue,
            Concept::Bottom => return Concept::Bottom,
            Concept::And(cs) => {
                flat.extend(cs);
            }
            other => {
                flat.insert(other);
            }
        }
    }
    if flat.is_empty() {
        return Concept::Top;
    }
    if flat.len() == 1 {
        return flat.into_iter().next().unwrap();
    }
    Concept::And(flat)
}

/// Port of `mkOr`: dual of `mk_and`.
pub fn mk_or<I: IntoIterator<Item = Concept>>(concepts: I) -> Concept {
    let mut flat: BTreeSet<Concept> = BTreeSet::new();
    for c in concepts {
        match c {
            Concept::Bottom => continue,
            Concept::Top => return Concept::Top,
            Concept::Or(cs) => {
                flat.extend(cs);
            }
            other => {
                flat.insert(other);
            }
        }
    }
    if flat.is_empty() {
        return Concept::Bottom;
    }
    if flat.len() == 1 {
        return flat.into_iter().next().unwrap();
    }
    Concept::Or(flat)
}

/// The filler of a data restriction, with a provably empty data range
/// replaced by `⊥` and a provably universal one (`rdfs:Literal` and its
/// equivalents) by `⊤`. Other fillers, including every value concept, are
/// returned unchanged. See `datatypes::extent`.
pub fn data_filler(filler: Concept) -> Concept {
    use super::datatypes::extent::{data_concept_extent, DataExtent};
    match &filler {
        Concept::Name(name) => match data_concept_extent(name) {
            Some(DataExtent::Empty) => Concept::Bottom,
            Some(DataExtent::Universal) => Concept::Top,
            None => filler,
        },
        _ => filler,
    }
}

/// `DataSomeValuesFrom(p R)`: `⊥` when `R` is empty, and the unqualified
/// `≥1 p` when `R` is universal (every data value lies in `R`, so the two
/// coincide; this is also the encoding of `DataMinCardinality(1 p)`).
pub fn data_some(role: Role, filler: Concept) -> Concept {
    match data_filler(filler) {
        Concept::Bottom => Concept::Bottom,
        Concept::Top => Concept::AtLeast(1, role, Box::new(Concept::Top)),
        filler => Concept::Exists(role, Box::new(filler)),
    }
}

/// `DataAllValuesFrom(p R)`: `⊤` when `R` is universal; `∀p.⊥` (p has no
/// value) when `R` is empty.
pub fn data_all(role: Role, filler: Concept) -> Concept {
    match data_filler(filler) {
        Concept::Top => Concept::Top,
        filler => Concept::Forall(role, Box::new(filler)),
    }
}

/// `DataMinCardinality(n p R)`: an empty `R` admits no successor, so the
/// restriction is `⊥` for `n ≥ 1` and `⊤` for `n = 0`.
pub fn data_at_least(n: i64, role: Role, filler: Concept) -> Concept {
    match data_filler(filler) {
        Concept::Bottom if n >= 1 => Concept::Bottom,
        Concept::Bottom => Concept::Top,
        // A finite range with fewer than `n` values has no `n` distinct
        // members: `≥ n p.R` is empty (`≥ 10 u.integer[1,9]`).
        filler if n >= 1 && finite_range_size(&filler).is_some_and(|size| size < n as u128) => Concept::Bottom,
        filler => Concept::AtLeast(n, role, Box::new(filler)),
    }
}

/// Size of a data-range filler that the datatype oracle decides as finite.
fn finite_range_size(filler: &Concept) -> Option<u128> {
    match filler {
        Concept::Name(name) if name.starts_with("__dt__") =>
            super::datatypes::data_range_size(name).filter(|&size| size != u128::MAX),
        _ => None,
    }
}

/// `DataMaxCardinality(n p R)`: an empty `R` has no successor to count, so
/// the restriction is `⊤`.
pub fn data_at_most(n: i64, role: Role, filler: Concept) -> Concept {
    match data_filler(filler) {
        Concept::Bottom => Concept::Top,
        // At most `|R|` distinct values lie in a finite `R`.
        filler if n >= 0 && finite_range_size(&filler).is_some_and(|size| size <= n as u128) => Concept::Top,
        filler => Concept::AtMost(n, role, Box::new(filler)),
    }
}

/// SROIQ axiom (TBox / RBox / ABox). Port of the `syntax` axiom dataclasses.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Axiom {
    // TBox
    SubClassOf(Concept, Concept),
    EquivalentClasses(Concept, Concept),
    DisjointClasses(Concept, Concept),
    // RBox
    RoleInclusion(String, String),
    RoleChain(Vec<String>, String),
    TransitiveRole(String),
    SymmetricRole(String),
    AsymmetricRole(String),
    ReflexiveRole(String),
    IrreflexiveRole(String),
    InverseRoles(String, String),
    FunctionalRole(String),
    InverseFunctionalRole(String),
    DisjointRoles(String, String),
    // ABox
    ConceptAssertion(Concept, String),
    RoleAssertion(String, String, String),
    /// `NegativeObjectPropertyAssertion(R a b)` (an inverse spelling arrives
    /// argument-swapped). Not clausified (the CB core drops ABox negations —
    /// sound for subsumption); consumed by the `abox_consistency` precheck,
    /// where a matching positive assertion is a genuine global inconsistency.
    NegativeRoleAssertion(String, String, String),
    SameIndividual(String, String),
    DifferentIndividuals(String, String),
    // SWRL DL-safe rule: body ⟶ head (conjunction of atoms each side). Variables
    // range only over named individuals (DL-safety). Consumed by the HT path; a
    // rule whose atoms we cannot represent is dropped wholesale (sound: a dropped
    // constraint can lose an inconsistency, never invent one).
    Rule(Vec<RuleAtom>, Vec<RuleAtom>),
    /// Retained concrete-domain rule obligation. It must be lowered by an
    /// exact datatype backend before ordinary object-rule publication.
    DataRule(Vec<RuleAtom>, Vec<RuleAtom>),
}

/// A term inside a SWRL rule atom: either a rule variable or a named individual.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RuleTerm {
    Var(String),
    Ind(String),
}

/// A preserved SWRL rule atom. Concrete-domain atoms are kept in `DataRule`
/// until an exact backend lowers them; they never enter the object-only worker.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RuleAtom {
    Class(Concept, RuleTerm),
    Role(String, RuleTerm, RuleTerm),
    Same(RuleTerm, RuleTerm),
    Diff(RuleTerm, RuleTerm),
    Data(String, RuleTerm, RuleDataTerm),
    Builtin(String, Vec<RuleDataTerm>),
    DataRange(String, RuleDataTerm),
}

/// Keep literal spellings separate from object individuals. The value decoder
/// decides datatype membership/equality later; the parser does not coerce them.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RuleDataTerm {
    Var(String),
    Literal(String),
    Iri(String),
}

impl Axiom {
    pub fn is_tbox(&self) -> bool {
        matches!(
            self,
            Axiom::SubClassOf(..) | Axiom::EquivalentClasses(..) | Axiom::DisjointClasses(..)
        )
    }
    pub fn is_rbox(&self) -> bool {
        matches!(
            self,
            Axiom::RoleInclusion(..)
                | Axiom::RoleChain(..)
                | Axiom::TransitiveRole(..)
                | Axiom::SymmetricRole(..)
                | Axiom::AsymmetricRole(..)
                | Axiom::ReflexiveRole(..)
                | Axiom::IrreflexiveRole(..)
                | Axiom::InverseRoles(..)
                | Axiom::FunctionalRole(..)
                | Axiom::InverseFunctionalRole(..)
                | Axiom::DisjointRoles(..)
        )
    }
    pub fn is_abox(&self) -> bool {
        matches!(
            self,
            Axiom::ConceptAssertion(..)
                | Axiom::RoleAssertion(..)
                | Axiom::NegativeRoleAssertion(..)
                | Axiom::SameIndividual(..)
                | Axiom::DifferentIndividuals(..)
        )
    }
}

/// Dedup-set entry: the axiom with its structural hash computed once, so the
/// set's growth rehashes a stored `u64` instead of re-walking every axiom.
/// Equality stays full structural equality, so the set holds exactly the
/// axioms the plain `Rc<Axiom>` set held.
struct SeenAxiom {
    hash: u64,
    axiom: std::rc::Rc<Axiom>,
}

impl SeenAxiom {
    /// `builder` must be the owning set's hasher, so equal axioms always get
    /// equal stored hashes.
    fn new(axiom: std::rc::Rc<Axiom>, builder: &crate::fxhash::FxBuild) -> Self {
        use std::hash::BuildHasher;
        SeenAxiom { hash: builder.hash_one(&*axiom), axiom }
    }
}

impl PartialEq for SeenAxiom {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && *self.axiom == *other.axiom
    }
}

impl Eq for SeenAxiom {}

impl std::hash::Hash for SeenAxiom {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

/// Port of `Ontology`. Python stores axioms in a `set` and derives tbox/rbox/
/// abox partitions on access (each itself a set). The structural canonicaliser
/// in `dump_clauses.canon` is emission-order independent, so we keep insertion
/// order and de-duplicate, which is sufficient for canonical equality.
/// Axioms are stored once behind an `Rc`; the dedup set shares the same
/// allocation instead of cloning every axiom (which doubled the AST memory).
#[derive(Default)]
pub struct Ontology {
    axioms: Vec<std::rc::Rc<Axiom>>,
    seen: crate::fxhash::FxHashSet<SeenAxiom>,
    /// Positive `DataPropertyAssertion(p a v)` axioms carried as the
    /// equivalent `ClassAssertion(DataHasValue(p v) a)` (OWL 2 Direct
    /// Semantics: `(a, v) in p` iff `a in exists p.{v}`). Counted only when the
    /// class assertion was newly added, so the ABox coverage certificate can
    /// match it against the source data-assertion count.
    data_assertions_as_class: u64,
    /// Source axioms the parser does not represent and whose omission is not
    /// entailment-neutral (keys, unsupported data axioms, unparsed DL-safe
    /// rules, unknown axiom kinds), by functional-syntax head. Published as
    /// dropped axioms of a consistent answer.
    dropped_source_axioms: std::collections::BTreeMap<String, u64>,
    /// Class assertions the conversion added. Equals `data_assertions_as_class`
    /// except when the literal-profile abstraction maps two source assertions
    /// to one class assertion.
    data_assertion_class_axioms: u64,
    /// Converted data assertions of the current parse call, committed by
    /// [`Ontology::commit_data_assertions_as_class`] only when the conversion
    /// is enabled and the literal vocabulary stays within its cap.
    pending_data_assertions: Vec<(Axiom, String)>,
    /// Distinct literals of committed conversions.
    data_assertion_literals: crate::fxhash::FxHashSet<String>,
    /// A cap overflow declines the conversion for the whole ontology.
    data_assertions_declined: bool,
    /// The source has a construct the literal-profile abstraction cannot see
    /// in the parsed axioms (a key, which the parser drops).
    literal_abstraction_blocked: bool,
    /// Repeated ABox axioms that `add` ignored, by source head. The typed
    /// ABox coverage check (`frontend::nominal_abox_meta`) counts them as
    /// covered: a repeated axiom adds nothing.
    duplicate_abox_axioms: std::collections::BTreeMap<&'static str, u64>,
    /// Data-property assertions `(individual, role, literal)` carried by
    /// `value_projection` when `KM_EXPORT_MODEL_ACTIVE` is set.
    projected_data_assertions: Vec<(String, String, String)>,
}

impl Ontology {
    pub fn new() -> Self {
        Ontology::default()
    }

    /// Replace every user datatype `D` (an `__dt__iri__` concept) that a
    /// `DatatypeDefinition(D R)` defines (frontend form: an equivalence of two
    /// `__dt__` concepts) by `R` in every axiom — including occurrences nested
    /// inside complex `__dt__c__...` data ranges and rule `DataRangeAtom`s —
    /// and drop the definitions. Definitions are resolved transitively; cyclic,
    /// conflicting, or unexpandable definitions return `Err(...)` instead of
    /// dropping definitions or answering on weakened ranges.
    pub fn inline_datatype_definitions(&mut self) -> Result<(), String> {
        use std::collections::{BTreeMap, BTreeSet};
        use super::parse::glue_literal;
        use super::sexpr::{Node, Parser};

        const MAX_DEPTH: usize = 64;
        const MAX_BYTES: usize = 1 << 20;

        fn decode_dt_concept_text(name: &str) -> Result<String, String> {
            let rest = name
                .strip_prefix("__dt__")
                .ok_or_else(|| format!("datatype definition: non-datatype target `{name}`"))?;
            if let Some(complex) = rest.strip_prefix("c__") {
                return Ok(complex.to_string());
            }
            if let Some(iri_enc) = rest.strip_prefix("iri__") {
                let (_, hex) = iri_enc
                    .split_once('_')
                    .ok_or_else(|| format!("datatype definition: malformed iri key `{name}`"))?;
                if hex.len() % 2 != 0 {
                    return Err(format!("datatype definition: malformed hex key `{name}`"));
                }
                let mut bytes = Vec::with_capacity(hex.len() / 2);
                for pair in hex.as_bytes().chunks_exact(2) {
                    let s = std::str::from_utf8(pair)
                        .map_err(|_| format!("datatype definition: invalid hex `{name}`"))?;
                    let b = u8::from_str_radix(s, 16)
                        .map_err(|_| format!("datatype definition: invalid hex `{name}`"))?;
                    bytes.push(b);
                }
                let raw = String::from_utf8(bytes)
                    .map_err(|_| format!("datatype definition: invalid utf8 `{name}`"))?;
                return Ok(format!("<{raw}>"));
            }
            if rest.starts_with("val__") || matches!(rest, "opaque" | "val") {
                return Err(format!("datatype definition: invalid target `{name}`"));
            }
            Ok(match rest {
                "Literal" => "rdfs:Literal".to_string(),
                "PlainLiteral" => "rdf:PlainLiteral".to_string(),
                "XMLLiteral" => "rdf:XMLLiteral".to_string(),
                "real" => "owl:real".to_string(),
                "rational" => "owl:rational".to_string(),
                other => format!("xsd:{other}"),
            })
        }

        fn text_to_dt_concept(text: &str) -> Result<Concept, String> {
            let node = Parser::new(text).parse()?;
            Ok(match node {
                Node::Atom(s) => Concept::Name(format!(
                    "__dt__{}",
                    super::datatypes::datatype_concept_key(s)
                )),
                _ => Concept::Name(format!("__dt__c__{text}")),
            })
        }

        fn check_lit(lit: &str, defs: &BTreeMap<String, String>) -> Result<(), String> {
            let Some(close) = lit.rfind('"') else { return Ok(()); };
            let Some(dt) = lit[close + 1..].strip_prefix("^^") else { return Ok(()); };
            let key = format!("__dt__{}", super::datatypes::datatype_concept_key(dt));
            if defs.contains_key(&key) {
                return Err(format!("datatype definition: literal cannot use defined datatype `{dt}`"));
            }
            Ok(())
        }

        fn resolve_key(
            key: &str,
            defs: &BTreeMap<String, String>,
            visiting: &mut BTreeSet<String>,
            resolved: &mut BTreeMap<String, String>,
            depth: usize,
        ) -> Result<String, String> {
            if let Some(done) = resolved.get(key) {
                return Ok(done.clone());
            }
            if depth > MAX_DEPTH {
                return Err("datatype definition expansion exceeded maximum depth".into());
            }
            if !visiting.insert(key.to_string()) {
                return Err(format!("cyclic datatype definition involving `{key}`"));
            }
            let rhs_name = defs
                .get(key)
                .ok_or_else(|| format!("missing datatype definition `{key}`"))?;
            let rhs_text = decode_dt_concept_text(rhs_name)?;
            let node = Parser::new(&rhs_text).parse()?;
            let expanded = expand_node(&node, defs, visiting, resolved, depth + 1)?;
            visiting.remove(key);
            if expanded.len() > MAX_BYTES {
                return Err("datatype definition expansion exceeds size limit".into());
            }
            resolved.insert(key.to_string(), expanded.clone());
            Ok(expanded)
        }

        fn expand_node(
            node: &Node<'_>,
            defs: &BTreeMap<String, String>,
            visiting: &mut BTreeSet<String>,
            resolved: &mut BTreeMap<String, String>,
            depth: usize,
        ) -> Result<String, String> {
            if depth > MAX_DEPTH {
                return Err("datatype definition expansion exceeded maximum depth".into());
            }
            match node {
                Node::Atom(tok) => {
                    let key = format!("__dt__{}", super::datatypes::datatype_concept_key(tok));
                    if defs.contains_key(&key) {
                        resolve_key(&key, defs, visiting, resolved, depth)
                    } else {
                        Ok((*tok).to_string())
                    }
                }
                Node::List("DataComplementOf", args) if args.len() == 1 => {
                    let inner = expand_node(&args[0], defs, visiting, resolved, depth + 1)?;
                    let out = format!("DataComplementOf({inner})");
                    if out.len() > MAX_BYTES {
                        return Err("datatype definition expansion exceeds size limit".into());
                    }
                    Ok(out)
                }
                Node::List(head @ ("DataIntersectionOf" | "DataUnionOf"), args) if args.len() >= 2 => {
                    let mut out = String::from(*head);
                    out.push('(');
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            out.push(' ');
                        }
                        out.push_str(&expand_node(arg, defs, visiting, resolved, depth + 1)?);
                        if out.len() > MAX_BYTES {
                            return Err("datatype definition expansion exceeds size limit".into());
                        }
                    }
                    out.push(')');
                    Ok(out)
                }
                Node::List("DataOneOf", args) if !args.is_empty() => {
                    let refs: Vec<&Node<'_>> = args.iter().collect();
                    let mut parts = Vec::new();
                    let mut i = 0;
                    while i < refs.len() {
                        let Some((lit, used)) = glue_literal(&refs, i) else {
                            return Err("datatype definition: malformed DataOneOf".into());
                        };
                        check_lit(&lit, defs)?;
                        parts.push(lit);
                        i += used;
                    }
                    Ok(format!("DataOneOf({})", parts.join(" ")))
                }
                Node::List("DatatypeRestriction", args) if !args.is_empty() => {
                    let Some(base) = args[0].as_atom() else {
                        return Err("datatype definition: malformed DatatypeRestriction".into());
                    };
                    let base_key = format!("__dt__{}", super::datatypes::datatype_concept_key(base));
                    if defs.contains_key(&base_key) {
                        return Err(format!(
                            "defined datatype `{base}` cannot be the base of DatatypeRestriction"
                        ));
                    }
                    let refs: Vec<&Node<'_>> = args.iter().collect();
                    let mut parts = vec![base.to_string()];
                    let mut i = 1;
                    while i < refs.len() {
                        let Some(facet) = refs[i].as_atom() else {
                            return Err("datatype definition: malformed DatatypeRestriction facet".into());
                        };
                        let Some((lit, used)) = glue_literal(&refs, i + 1) else {
                            return Err("datatype definition: malformed DatatypeRestriction value".into());
                        };
                        check_lit(&lit, defs)?;
                        parts.push(facet.to_string());
                        parts.push(lit);
                        i += 1 + used;
                    }
                    Ok(format!("DatatypeRestriction({})", parts.join(" ")))
                }
                Node::List(other, _) => Err(format!(
                    "datatype definition: unsupported data range `{other}`"
                )),
            }
        }

        let mut defs: BTreeMap<String, String> = BTreeMap::new();
        for axiom in &self.axioms {
            if let Axiom::EquivalentClasses(Concept::Name(left), Concept::Name(target)) = axiom.as_ref() {
                if left.starts_with("__dt__iri__") && target.starts_with("__dt__") {
                    if let Some(prev) = defs.insert(left.clone(), target.clone()) {
                        if prev != *target {
                            return Err(format!("datatype definition: conflicting definitions for `{left}`"));
                        }
                    }
                }
            }
        }
        if defs.is_empty() {
            return Ok(());
        }
        let mut resolved_text: BTreeMap<String, String> = BTreeMap::new();
        let mut resolved_concepts: BTreeMap<String, Concept> = BTreeMap::new();
        let keys: Vec<String> = defs.keys().cloned().collect();
        for key in &keys {
            let mut visiting = BTreeSet::new();
            let text = resolve_key(key, &defs, &mut visiting, &mut resolved_text, 0)?;
            resolved_concepts.insert(key.clone(), text_to_dt_concept(&text)?);
        }

        fn is_data_name(concept: &Concept) -> bool {
            matches!(concept, Concept::Name(name) if name.starts_with("__dt__"))
        }
        fn trivial(concept: &Concept) -> bool {
            matches!(concept, Concept::Top | Concept::Bottom)
        }
        fn rewrite(
            concept: &Concept,
            defs: &BTreeMap<String, String>,
            resolved_text: &mut BTreeMap<String, String>,
            resolved_concepts: &BTreeMap<String, Concept>,
        ) -> Result<Concept, String> {
            Ok(match concept {
                Concept::Name(name) => {
                    if let Some(target) = resolved_concepts.get(name) {
                        target.clone()
                    } else if let Some(text) = name.strip_prefix("__dt__c__") {
                        let node = Parser::new(text).parse()?;
                        let mut visiting = BTreeSet::new();
                        let expanded = expand_node(&node, defs, &mut visiting, resolved_text, 0)?;
                        text_to_dt_concept(&expanded)?
                    } else {
                        concept.clone()
                    }
                }
                Concept::Not(inner) => Concept::Not(Box::new(rewrite(
                    inner,
                    defs,
                    resolved_text,
                    resolved_concepts,
                )?)),
                Concept::And(items) => {
                    let mut out = BTreeSet::new();
                    for c in items {
                        out.insert(rewrite(c, defs, resolved_text, resolved_concepts)?);
                    }
                    if out.iter().any(trivial) { mk_and(out) } else { Concept::And(out) }
                }
                Concept::Or(items) => {
                    let mut out = BTreeSet::new();
                    for c in items {
                        out.insert(rewrite(c, defs, resolved_text, resolved_concepts)?);
                    }
                    if out.iter().any(trivial) { mk_or(out) } else { Concept::Or(out) }
                }
                Concept::Exists(role, filler) if is_data_name(filler) => data_some(
                    role.clone(),
                    rewrite(filler, defs, resolved_text, resolved_concepts)?,
                ),
                Concept::Forall(role, filler) if is_data_name(filler) => data_all(
                    role.clone(),
                    rewrite(filler, defs, resolved_text, resolved_concepts)?,
                ),
                Concept::AtLeast(n, role, filler) if is_data_name(filler) => data_at_least(
                    *n,
                    role.clone(),
                    rewrite(filler, defs, resolved_text, resolved_concepts)?,
                ),
                Concept::AtMost(n, role, filler) if is_data_name(filler) => data_at_most(
                    *n,
                    role.clone(),
                    rewrite(filler, defs, resolved_text, resolved_concepts)?,
                ),
                Concept::Exists(role, filler) => Concept::Exists(
                    role.clone(),
                    Box::new(rewrite(filler, defs, resolved_text, resolved_concepts)?),
                ),
                Concept::Forall(role, filler) => Concept::Forall(
                    role.clone(),
                    Box::new(rewrite(filler, defs, resolved_text, resolved_concepts)?),
                ),
                Concept::AtLeast(n, role, filler) => Concept::AtLeast(
                    *n,
                    role.clone(),
                    Box::new(rewrite(filler, defs, resolved_text, resolved_concepts)?),
                ),
                Concept::AtMost(n, role, filler) => Concept::AtMost(
                    *n,
                    role.clone(),
                    Box::new(rewrite(filler, defs, resolved_text, resolved_concepts)?),
                ),
                other => other.clone(),
            })
        }
        fn rewrite_rule_atoms(
            atoms: &[RuleAtom],
            defs: &BTreeMap<String, String>,
            resolved_text: &mut BTreeMap<String, String>,
            resolved_concepts: &BTreeMap<String, Concept>,
        ) -> Result<Vec<RuleAtom>, String> {
            let mut out = Vec::with_capacity(atoms.len());
            for atom in atoms {
                out.push(match atom {
                    RuleAtom::Class(c, t) => RuleAtom::Class(
                        rewrite(c, defs, resolved_text, resolved_concepts)?,
                        t.clone(),
                    ),
                    RuleAtom::DataRange(text, dt) => {
                        let node = Parser::new(text).parse()?;
                        let mut visiting = BTreeSet::new();
                        let expanded = expand_node(&node, defs, &mut visiting, resolved_text, 0)?;
                        RuleAtom::DataRange(expanded, dt.clone())
                    }
                    other => other.clone(),
                });
            }
            Ok(out)
        }

        let old = std::mem::take(&mut self.axioms);
        self.seen.clear();
        for axiom in old {
            let rewritten = match axiom.as_ref() {
                Axiom::EquivalentClasses(Concept::Name(left), Concept::Name(target))
                    if defs.contains_key(left) && target.starts_with("__dt__") =>
                {
                    continue
                }
                Axiom::SubClassOf(a, b) => Axiom::SubClassOf(
                    rewrite(a, &defs, &mut resolved_text, &resolved_concepts)?,
                    rewrite(b, &defs, &mut resolved_text, &resolved_concepts)?,
                ),
                Axiom::EquivalentClasses(a, b) => Axiom::EquivalentClasses(
                    rewrite(a, &defs, &mut resolved_text, &resolved_concepts)?,
                    rewrite(b, &defs, &mut resolved_text, &resolved_concepts)?,
                ),
                Axiom::DisjointClasses(a, b) => Axiom::DisjointClasses(
                    rewrite(a, &defs, &mut resolved_text, &resolved_concepts)?,
                    rewrite(b, &defs, &mut resolved_text, &resolved_concepts)?,
                ),
                Axiom::ConceptAssertion(a, individual) => Axiom::ConceptAssertion(
                    rewrite(a, &defs, &mut resolved_text, &resolved_concepts)?,
                    individual.clone(),
                ),
                Axiom::Rule(body, head) => Axiom::Rule(
                    rewrite_rule_atoms(body, &defs, &mut resolved_text, &resolved_concepts)?,
                    rewrite_rule_atoms(head, &defs, &mut resolved_text, &resolved_concepts)?,
                ),
                Axiom::DataRule(body, head) => Axiom::DataRule(
                    rewrite_rule_atoms(body, &defs, &mut resolved_text, &resolved_concepts)?,
                    rewrite_rule_atoms(head, &defs, &mut resolved_text, &resolved_concepts)?,
                ),
                other => other.clone(),
            };
            self.add_new(rewritten);
        }
        Ok(())
    }

    /// Replace every axiom in the ontology using `f`, preserving all metadata
    /// fields and re-deduplicating via `add_new`.
    pub(crate) fn map_axioms(&mut self, mut f: impl FnMut(&Axiom, &mut Vec<Axiom>)) {
        let old = std::mem::take(&mut self.axioms);
        self.seen.clear();
        let mut buf = Vec::new();
        for axiom in old {
            buf.clear();
            f(axiom.as_ref(), &mut buf);
            for out in buf.drain(..) {
                self.add_new(out);
            }
        }
    }

    /// Provably model-preserving simplification of cardinality restrictions
    /// using global RBox functionality and global finite `DataPropertyRange`
    /// axioms (propagated along `RoleInclusion` and `InverseRoles`):
    /// - If `r` (or any super-role `s` with `r ⊑* s`) is globally functional
    ///   (resp. inverse-functional for `r⁻`), every individual has at most 1
    ///   `r`-successor, so `≥n r.F ≡ ⊥` (`n ≥ 2`) and `≤n r.F ≡ ⊤` (`n ≥ 1`).
    /// - If `p` (and its super-properties) has global `DataPropertyRange`s
    ///   whose intersection with `F` has a provable finite upper bound `K`,
    ///   then `≥n p.F ≡ ⊥` (`n > K`) and `≤n p.F ≡ ⊤` (`n ≥ K`).
    ///
    /// Minimum cardinality bound rewritten by global functional/finite-range
    /// simplification. Small bounds (`< 64`) are cheap to reason about natively
    /// and are left untouched so downstream datatype-gate and blocking-order
    /// invariants stay identical to the unsimplified AST.
    const MIN_CARDINALITY_FOR_GLOBAL_SIMPLIFY: i64 = 64;

    /// Fast-exits with zero allocation when no cardinality restriction `>= 64` occurs.
    pub fn simplify_global_cardinality_bounds(&mut self, simplify_functional: bool) {
        fn scan_card(c: &Concept, any_card: &mut bool, any_dt_or_bot_filler: &mut bool) {
            match c {
                Concept::AtLeast(n, _, f) | Concept::AtMost(n, _, f) => {
                    if *n >= Ontology::MIN_CARDINALITY_FOR_GLOBAL_SIMPLIFY {
                        *any_card = true;
                        if matches!(f.as_ref(), Concept::Bottom)
                            || matches!(f.as_ref(), Concept::Name(s) if s.starts_with("__dt__"))
                        {
                            *any_dt_or_bot_filler = true;
                        }
                    }
                    scan_card(f, any_card, any_dt_or_bot_filler);
                }
                Concept::Not(b) | Concept::Exists(_, b) | Concept::Forall(_, b) => {
                    scan_card(b, any_card, any_dt_or_bot_filler);
                }
                Concept::And(cs) | Concept::Or(cs) => {
                    for item in cs {
                        scan_card(item, any_card, any_dt_or_bot_filler);
                    }
                }
                _ => {}
            }
        }
        let mut any_card = false;
        let mut any_dt_or_bot_filler = false;
        for ax in &self.axioms {
            match ax.as_ref() {
                Axiom::SubClassOf(a, b)
                | Axiom::EquivalentClasses(a, b)
                | Axiom::DisjointClasses(a, b) => {
                    scan_card(a, &mut any_card, &mut any_dt_or_bot_filler);
                    scan_card(b, &mut any_card, &mut any_dt_or_bot_filler);
                }
                Axiom::ConceptAssertion(c, _) => {
                    scan_card(c, &mut any_card, &mut any_dt_or_bot_filler);
                }
                Axiom::Rule(b, h) | Axiom::DataRule(b, h) => {
                    for a in b.iter().chain(h.iter()) {
                        if let RuleAtom::Class(c, _) = a {
                            scan_card(c, &mut any_card, &mut any_dt_or_bot_filler);
                        }
                    }
                }
                _ => {}
            }
        }
        if !any_card {
            return;
        }

        use crate::fxhash::{FxHashMap, FxHashSet};
        let mut direct_supers: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
        let mut inverses: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
        let mut func_direct: FxHashSet<&str> = FxHashSet::default();
        let mut inv_func_direct: FxHashSet<&str> = FxHashSet::default();
        let mut direct_dt_ranges: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
        let mut empty_range_roles: FxHashSet<&str> = FxHashSet::default();

        fn collect_global_range<'a>(
            c: &'a Concept,
            direct_dt_ranges: &mut FxHashMap<&'a str, Vec<&'a str>>,
            empty_range_roles: &mut FxHashSet<&'a str>,
        ) {
            match c {
                Concept::And(items) => {
                    for item in items {
                        collect_global_range(item, direct_dt_ranges, empty_range_roles);
                    }
                }
                Concept::Forall(Role::Name(p), filler) => match filler.as_ref() {
                    Concept::Bottom => {
                        empty_range_roles.insert(p.as_str());
                    }
                    Concept::Name(dt) if dt.starts_with("__dt__") => {
                        direct_dt_ranges
                            .entry(p.as_str())
                            .or_default()
                            .push(dt.as_str());
                    }
                    _ => {}
                },
                _ => {}
            }
        }

        for ax in &self.axioms {
            match ax.as_ref() {
                Axiom::RoleInclusion(sub, sup) => {
                    direct_supers
                        .entry(sub.as_str())
                        .or_default()
                        .push(sup.as_str());
                }
                Axiom::InverseRoles(a, b) => {
                    inverses.entry(a.as_str()).or_default().push(b.as_str());
                    inverses.entry(b.as_str()).or_default().push(a.as_str());
                }
                Axiom::FunctionalRole(r) => {
                    func_direct.insert(r.as_str());
                }
                Axiom::InverseFunctionalRole(r) => {
                    inv_func_direct.insert(r.as_str());
                }
                Axiom::SubClassOf(Concept::Top, rhs) => {
                    collect_global_range(rhs, &mut direct_dt_ranges, &mut empty_range_roles);
                }
                _ => {}
            }
        }

        if !any_dt_or_bot_filler
            && func_direct.is_empty()
            && inv_func_direct.is_empty()
            && direct_dt_ranges.is_empty()
            && empty_range_roles.is_empty()
        {
            return;
        }

        fn super_closure<'s, 'c>(
            start: &'c str,
            direct_supers: &FxHashMap<&'s str, Vec<&'s str>>,
        ) -> Vec<&'c str>
        where
            's: 'c,
        {
            let mut visited: FxHashSet<&'c str> = FxHashSet::default();
            let mut stack: Vec<&'c str> = vec![start];
            let mut out: Vec<&'c str> = Vec::new();
            while let Some(cur) = stack.pop() {
                if !visited.insert(cur) {
                    continue;
                }
                out.push(cur);
                if let Some(sups) = direct_supers.get(cur) {
                    for &s in sups {
                        if !visited.contains(s) {
                            stack.push(s);
                        }
                    }
                }
            }
            out
        }

        let role_is_functional = |role: &Role| -> bool {
            if !simplify_functional {
                return false;
            }
            match role {
                Role::Name(r) => {
                    let supers = super_closure(r.as_str(), &direct_supers);
                    supers.iter().any(|&s| {
                        func_direct.contains(s)
                            || inverses
                                .get(s)
                                .is_some_and(|invs| invs.iter().any(|inv| inv_func_direct.contains(inv)))
                    })
                }
                Role::Inverse(r) => {
                    let supers = super_closure(r.as_str(), &direct_supers);
                    supers.iter().any(|&s| {
                        inv_func_direct.contains(s)
                            || inverses
                                .get(s)
                                .is_some_and(|invs| invs.iter().any(|inv| func_direct.contains(inv)))
                    })
                }
                Role::Universal => false,
            }
        };

        let mut dt_cap_cache: FxHashMap<(String, Option<String>), Option<u128>> =
            FxHashMap::default();
        let mut range_upper_bound = |role: &Role, filler: &Concept| -> Option<u128> {
            let Role::Name(p) = role else {
                return None;
            };
            let filler_dt = match filler {
                Concept::Name(name) if name.starts_with("__dt__") => Some(name.as_str()),
                Concept::Bottom => return Some(0),
                _ => None,
            };
            let key = (p.clone(), filler_dt.map(str::to_string));
            if let Some(&cached) = dt_cap_cache.get(&key) {
                return cached;
            }
            let supers = super_closure(p.as_str(), &direct_supers);
            if supers.iter().any(|s| empty_range_roles.contains(s)) {
                dt_cap_cache.insert(key, Some(0));
                return Some(0);
            }
            let mut dt_names: Vec<&str> = Vec::new();
            for s in supers {
                if let Some(rs) = direct_dt_ranges.get(s) {
                    dt_names.extend(rs.iter().copied());
                }
            }
            if let Some(f) = filler_dt {
                dt_names.push(f);
            }
            let cap = if dt_names.is_empty() {
                None
            } else {
                super::datatypes::data_range_intersection_upper_bound(&dt_names)
            };
            dt_cap_cache.insert(key, cap);
            cap
        };

        fn rewrite_concept(
            c: &Concept,
            role_is_functional: &impl Fn(&Role) -> bool,
            range_upper_bound: &mut impl FnMut(&Role, &Concept) -> Option<u128>,
            changed: &mut bool,
        ) -> Concept {
            match c {
                Concept::Not(b) => {
                    let nb = rewrite_concept(b, role_is_functional, range_upper_bound, changed);
                    Concept::Not(Box::new(nb))
                }
                Concept::And(items) => {
                    let mut local = false;
                    let out: Vec<Concept> = items
                        .iter()
                        .map(|d| rewrite_concept(d, role_is_functional, range_upper_bound, &mut local))
                        .collect();
                    if local {
                        *changed = true;
                        mk_and(out)
                    } else {
                        c.clone()
                    }
                }
                Concept::Or(items) => {
                    let mut local = false;
                    let out: Vec<Concept> = items
                        .iter()
                        .map(|d| rewrite_concept(d, role_is_functional, range_upper_bound, &mut local))
                        .collect();
                    if local {
                        *changed = true;
                        mk_or(out)
                    } else {
                        c.clone()
                    }
                }
                Concept::Exists(r, f) => {
                    let nf = rewrite_concept(f, role_is_functional, range_upper_bound, changed);
                    Concept::Exists(r.clone(), Box::new(nf))
                }
                Concept::Forall(r, f) => {
                    let nf = rewrite_concept(f, role_is_functional, range_upper_bound, changed);
                    Concept::Forall(r.clone(), Box::new(nf))
                }
                Concept::AtLeast(n, r, f) => {
                    let nf = rewrite_concept(f, role_is_functional, range_upper_bound, changed);
                    if *n >= Ontology::MIN_CARDINALITY_FOR_GLOBAL_SIMPLIFY {
                        if role_is_functional(r) {
                            *changed = true;
                            return Concept::Bottom;
                        }
                        if let Some(cap) = range_upper_bound(r, &nf) {
                            if (*n as u128) > cap {
                                *changed = true;
                                return Concept::Bottom;
                            }
                        }
                    }
                    Concept::AtLeast(*n, r.clone(), Box::new(nf))
                }
                Concept::AtMost(n, r, f) => {
                    let nf = rewrite_concept(f, role_is_functional, range_upper_bound, changed);
                    if *n >= Ontology::MIN_CARDINALITY_FOR_GLOBAL_SIMPLIFY {
                        if role_is_functional(r) {
                            *changed = true;
                            return Concept::Top;
                        }
                        if let Some(cap) = range_upper_bound(r, &nf) {
                            if (*n as u128) >= cap {
                                *changed = true;
                                return Concept::Top;
                            }
                        }
                    }
                    Concept::AtMost(*n, r.clone(), Box::new(nf))
                }
                other => other.clone(),
            }
        }

        fn rewrite_rule_atoms(
            atoms: &[RuleAtom],
            role_is_functional: &impl Fn(&Role) -> bool,
            range_upper_bound: &mut impl FnMut(&Role, &Concept) -> Option<u128>,
            changed: &mut bool,
        ) -> Vec<RuleAtom> {
            atoms
                .iter()
                .map(|a| match a {
                    RuleAtom::Class(c, t) => RuleAtom::Class(
                        rewrite_concept(c, role_is_functional, range_upper_bound, changed),
                        t.clone(),
                    ),
                    other => other.clone(),
                })
                .collect()
        }

        let mut any_changed = false;
        let mut rebuilt: Vec<Axiom> = Vec::with_capacity(self.axioms.len());
        for ax in &self.axioms {
            let mut ax_changed = false;
            let next = match ax.as_ref() {
                Axiom::SubClassOf(a, b) => Axiom::SubClassOf(
                    rewrite_concept(a, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                    rewrite_concept(b, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                ),
                Axiom::EquivalentClasses(a, b) => Axiom::EquivalentClasses(
                    rewrite_concept(a, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                    rewrite_concept(b, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                ),
                Axiom::DisjointClasses(a, b) => Axiom::DisjointClasses(
                    rewrite_concept(a, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                    rewrite_concept(b, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                ),
                Axiom::ConceptAssertion(c, ind) => Axiom::ConceptAssertion(
                    rewrite_concept(c, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                    ind.clone(),
                ),
                Axiom::Rule(b, h) => Axiom::Rule(
                    rewrite_rule_atoms(b, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                    rewrite_rule_atoms(h, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                ),
                Axiom::DataRule(b, h) => Axiom::DataRule(
                    rewrite_rule_atoms(b, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                    rewrite_rule_atoms(h, &role_is_functional, &mut range_upper_bound, &mut ax_changed),
                ),
                other => other.clone(),
            };
            any_changed |= ax_changed;
            rebuilt.push(next);
        }
        if any_changed {
            self.axioms.clear();
            self.seen.clear();
            for ax in rebuilt {
                self.add_new(ax);
            }
        }
    }

    /// Every axiom, in insertion order.
    pub fn axioms_iter(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms.iter().map(|axiom| axiom.as_ref())
    }

    /// Mirror `Ontology.add` over a `set`: ignore duplicate axioms.
    pub fn add(&mut self, ax: Axiom) {
        let head = match &ax {
            Axiom::ConceptAssertion(..) => Some("ClassAssertion"),
            Axiom::RoleAssertion(..) => Some("ObjectPropertyAssertion"),
            Axiom::NegativeRoleAssertion(..) => Some("NegativeObjectPropertyAssertion"),
            Axiom::SameIndividual(..) => Some("SameIndividual"),
            Axiom::DifferentIndividuals(..) => Some("DifferentIndividuals"),
            // A rule written twice is one rule; the count keeps the source
            // and parsed rule totals comparable.
            Axiom::Rule(..) => Some("DLSafeRule"),
            Axiom::DataRule(..) => Some("DataRule"),
            _ => None,
        };
        // Only source axioms come through `add`; the data-assertion
        // conversions use `add_new` and keep their own counts.
        if !self.add_new(ax) {
            if let Some(head) = head {
                *self.duplicate_abox_axioms.entry(head).or_default() += 1;
            }
        }
    }

    /// `add`, reporting whether the axiom was not already present.
    pub fn add_new(&mut self, ax: Axiom) -> bool {
        let ax = std::rc::Rc::new(ax);
        let entry = SeenAxiom::new(ax.clone(), self.seen.hasher());
        if self.seen.insert(entry) {
            self.axioms.push(ax);
            true
        } else {
            false
        }
    }

    /// Add a `NegativeDataPropertyAssertion` converted to its class
    /// assertion `a : ¬∃p.{v}`. It is counted with the converted data
    /// assertions and blocks the literal-profile abstraction, which does not
    /// preserve the identity of `v`.
    pub fn add_negative_data_assertion(&mut self, axiom: Axiom) {
        self.literal_abstraction_blocked = true;
        if self.add_new(axiom) {
            self.data_assertion_class_axioms += 1;
        }
        self.data_assertions_as_class += 1;
    }

    /// Record a `DataPropertyAssertion` converted to its `DataHasValue`
    /// class assertion; `literal` is the glued literal it introduces.
    pub fn defer_data_assertion_as_class(&mut self, axiom: Axiom, literal: String) {
        if !self.data_assertions_declined {
            self.pending_data_assertions.push((axiom, literal));
        }
    }

    /// Add the deferred conversions when the literal vocabulary stays within
    /// `cap` distinct values; otherwise drop them all and decline every later
    /// conversion, so the ontology is exactly the one built without them (the
    /// data assertions stay unsupported, as before). The datatype relation
    /// clauses are pairwise in the value vocabulary, so this bounds the
    /// frontend cost of the conversion.
    pub fn commit_data_assertions_as_class(&mut self, cap: usize) {
        let pending = std::mem::take(&mut self.pending_data_assertions);
        if pending.is_empty() || self.data_assertions_declined {
            return;
        }
        // Groups of data properties that the TBox uses only through
        // functionality, `≤ 1`, domains, atomic ranges and sub-properties are
        // carried at the object level (`value_projection`): no data
        // successor is created for their asserted values.
        let pending = self.project_data_assertions(pending);
        if pending.is_empty() {
            return;
        }
        let mut literals = self.data_assertion_literals.clone();
        for (_, literal) in &pending {
            literals.insert(literal.clone());
        }
        if literals.len() > cap {
            // Above the cap, carry each literal as the representative of the
            // profile the TBox observes (`literal_profiles`), when no
            // construct observes more than profiles. Otherwise every literal
            // is carried with its own identity below: the datatype relations
            // of a large vocabulary are linear (`datatypes::
            // linear_value_relation_clauses`), so the cap only selects the
            // smaller of two exact encodings and never declines.
            if let Some(abstracted) = self.abstract_data_assertion_literals(&pending) {
                {
                    let abstracted: Vec<(Axiom, String)> = abstracted;
                    for (axiom, literal) in abstracted {
                        self.data_assertion_literals.insert(literal);
                        if self.add_new(axiom) {
                            self.data_assertion_class_axioms += 1;
                        }
                        // Each source occurrence is carried, even when its
                        // abstraction coincides with another one or repeats
                        // an earlier occurrence of the same assertion (the
                        // source count it is compared with counts
                        // occurrences).
                        self.data_assertions_as_class += 1;
                    }
                }
                return;
            }
        }
        self.data_assertion_literals = literals;
        for (axiom, _) in pending {
            if self.add_new(axiom) {
                self.data_assertion_class_axioms += 1;
            }
            // A repeated source assertion, or one whose class assertion the
            // source also states, is carried by the axiom already present.
            // Count every occurrence: the uncarried count subtracts this from
            // the source occurrence count (2026-10-30, fr217).
            self.data_assertions_as_class += 1;
        }
    }

    /// Carry the assertions of every admissible group through
    /// `value_projection` and return the others.
    fn project_data_assertions(&mut self, pending: Vec<(Axiom, String)>) -> Vec<(Axiom, String)> {
        use super::value_projection as vp;
        if std::env::var_os("KM_NO_VALUE_PROJECTION").is_some() {
            return pending;
        }
        let views: Vec<Option<(String, String)>> = pending.iter().map(|(axiom, _)| match axiom {
            Axiom::ConceptAssertion(Concept::Exists(Role::Name(role), _), individual) =>
                Some((role.clone(), individual.clone())),
            _ => None,
        }).collect();
        if views.iter().any(Option::is_none) {
            return pending;
        }
        let assertions: Vec<vp::DataAssertion> = pending.iter().zip(&views).map(|((_, literal), view)| {
            let (role, individual) = view.as_ref().unwrap();
            vp::DataAssertion { role, individual, literal }
        }).collect();
        let axioms: Vec<&Axiom> = self.axioms.iter().map(|axiom| axiom.as_ref()).collect();
        let projection = vp::project(&axioms, &assertions, self.literal_abstraction_blocked);
        drop(assertions);
        if !projection.projected.iter().any(|&p| p) {
            return pending;
        }
        for axiom in projection.axioms {
            let is_assertion = matches!(axiom, Axiom::ConceptAssertion(..));
            if self.add_new(axiom) && is_assertion {
                self.data_assertion_class_axioms += 1;
            }
        }
        let export_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
        let mut sub_roles: std::collections::BTreeMap<String, Vec<String>> =
            std::collections::BTreeMap::new();
        if export_active {
            for ax in &self.axioms {
                if let Axiom::RoleInclusion(sub, sup) = ax.as_ref() {
                    sub_roles.entry(sub.clone()).or_default().push(sup.clone());
                }
            }
        }
        let mut rest = Vec::new();
        for ((axiom, literal), projected) in pending.into_iter().zip(projection.projected) {
            if projected {
                // Every source occurrence counts, repeated ones included (the
                // uncarried count compares with the occurrence count, fr217).
                self.data_assertions_as_class += 1;
                if export_active {
                    if let Axiom::ConceptAssertion(Concept::Exists(Role::Name(role), _), ind) =
                        &axiom
                    {
                        let mut stack = vec![role.clone()];
                        let mut seen = std::collections::BTreeSet::new();
                        while let Some(r) = stack.pop() {
                            if seen.insert(r.clone()) {
                                self.projected_data_assertions.push((
                                    ind.clone(),
                                    r.clone(),
                                    literal.clone(),
                                ));
                                if let Some(sups) = sub_roles.get(&r) {
                                    stack.extend(sups.iter().cloned());
                                }
                            }
                        }
                    }
                }
            } else {
                rest.push((axiom, literal));
            }
        }
        rest
    }

    pub fn take_projected_data_assertions(&mut self) -> Vec<(String, String, String)> {
        std::mem::take(&mut self.projected_data_assertions)
    }

    pub fn set_projected_data_assertions(&mut self, values: Vec<(String, String, String)>) {
        self.projected_data_assertions = values;
    }

    /// Class assertions added by the data-assertion conversion.
    pub fn data_assertion_class_axioms(&self) -> u64 {
        self.data_assertion_class_axioms
    }

    /// Record that the source has a construct that blocks the literal-profile
    /// abstraction although the parsed axioms do not show it (a key).
    pub fn block_literal_abstraction(&mut self) {
        self.literal_abstraction_blocked = true;
    }

    /// The pending conversions with every literal replaced by the
    /// representative of its profile, or `None` when a construct observes
    /// more than profiles or the representatives still exceed `cap`.
    fn abstract_data_assertion_literals(
        &self,
        pending: &[(Axiom, String)],
    ) -> Option<Vec<(Axiom, String)>> {
        use super::literal_profiles as lp;
        if self.literal_abstraction_blocked || !self.data_assertion_literals.is_empty() {
            return None;
        }
        let axioms: Vec<&Axiom> = self.axioms.iter().map(|a| a.as_ref())
            .chain(pending.iter().map(|(axiom, _)| axiom))
            .collect();
        if lp::blocking_construct(&axioms).is_some() {
            return None;
        }
        let observed = lp::observables(&self.axioms.iter().map(|a| a.as_ref()).collect::<Vec<_>>());
        let mut order: Vec<String> = Vec::new();
        let mut seen: crate::fxhash::FxHashSet<&str> = Default::default();
        for (_, literal) in pending {
            if seen.insert(literal.as_str()) {
                order.push(literal.clone());
            }
        }
        let representative: std::collections::HashMap<&str, String> = order.iter()
            .map(String::as_str)
            .zip(lp::representatives(&order, &observed))
            .collect();
        pending.iter().map(|(axiom, literal)| {
            let rep = representative[literal.as_str()].clone();
            let Axiom::ConceptAssertion(Concept::Exists(role, _), individual) = axiom else {
                return None;
            };
            Some((
                Axiom::ConceptAssertion(
                    Concept::Exists(role.clone(), Box::new(Concept::Name(format!("__dt__val__{rep}")))),
                    individual.clone(),
                ),
                rep,
            ))
        }).collect()
    }

    /// Record a source axiom the parser drops (see `dropped_source_axioms`).
    /// A source ABox axiom that holds in every interpretation and adds no
    /// parsed axiom (`DifferentIndividuals(:a :a)`, one individual after
    /// removing repeats). Counted like a repeated axiom: covered, no pair.
    pub fn note_vacuous_abox_axiom(&mut self, head: &'static str) {
        *self.duplicate_abox_axioms.entry(head).or_default() += 1;
    }

    pub fn drop_source_axiom(&mut self, head: &str) {
        *self.dropped_source_axioms.entry(head.to_string()).or_default() += 1;
    }

    /// Dropped non-neutral source axioms by functional-syntax head.
    /// Repeated ABox axioms ignored by `add`, for the ABox coverage check.
    pub fn duplicate_abox_axioms(&self, head: &str) -> u64 {
        self.duplicate_abox_axioms.get(head).copied().unwrap_or(0)
    }

    pub fn dropped_source_axioms(&self) -> &std::collections::BTreeMap<String, u64> {
        &self.dropped_source_axioms
    }

    pub fn data_assertions_as_class(&self) -> u64 {
        self.data_assertions_as_class
    }

    pub fn tbox(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms
            .iter()
            .map(|a| a.as_ref())
            .filter(|a| a.is_tbox())
    }
    pub fn rbox(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms
            .iter()
            .map(|a| a.as_ref())
            .filter(|a| a.is_rbox())
    }
    pub fn abox(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms
            .iter()
            .map(|a| a.as_ref())
            .filter(|a| a.is_abox())
    }
    /// SWRL DL-safe rules (consumed by the HT path).
    pub fn rules(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms
            .iter()
            .map(|a| a.as_ref())
            .filter(|a| matches!(a, Axiom::Rule(..)))
    }

    pub fn datatype_rules(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms.iter().map(|a| a.as_ref())
            .filter(|a| matches!(a, Axiom::DataRule(..)))
    }

    /// Drop every axiom for which `keep` is false, returning how many went.
    ///
    /// The duplicate-suppression set is kept in step, so a later `add` of a
    /// removed axiom re-inserts it.
    pub fn retain_axioms(&mut self, keep: impl Fn(&Axiom) -> bool) -> usize {
        let before = self.axioms.len();
        self.axioms.retain(|ax| {
            if keep(ax) {
                return true;
            }
            let entry = SeenAxiom::new(ax.clone(), self.seen.hasher());
            self.seen.remove(&entry);
            false
        });
        before - self.axioms.len()
    }
}

/// Provably model-preserving simplification of finite-range data cardinalities
/// over `SourceAxiomMeta` inside the symbolic-source bridge (after
/// `ofn_to_symbolic_frontend` and `datatype_bridge_route_exact` have already
/// run). Returns `None` with zero allocations when no cardinality simplifies.
pub(crate) fn simplify_source_axioms_finite_data_cardinalities(
    axioms: &[crate::json_io::SourceAxiomMeta],
    role_supers: &[(&str, &str)],
) -> Option<Vec<crate::json_io::SourceAxiomMeta>> {
    use crate::fxhash::{FxHashMap, FxHashSet};

    fn scan(c: &Concept, any_card: &mut bool, any_dt_filler: &mut bool) {
        match c {
            Concept::AtLeast(n, _, f) | Concept::AtMost(n, _, f) => {
                if *n >= Ontology::MIN_CARDINALITY_FOR_GLOBAL_SIMPLIFY {
                    *any_card = true;
                    if matches!(f.as_ref(), Concept::Bottom)
                        || matches!(f.as_ref(), Concept::Name(s) if s.starts_with("__dt__"))
                    {
                        *any_dt_filler = true;
                    }
                }
                scan(f, any_card, any_dt_filler);
            }
            Concept::Not(b) | Concept::Exists(_, b) | Concept::Forall(_, b) => {
                scan(b, any_card, any_dt_filler);
            }
            Concept::And(cs) | Concept::Or(cs) => {
                for item in cs {
                    scan(item, any_card, any_dt_filler);
                }
            }
            _ => {}
        }
    }

    let mut any_card = false;
    let mut any_dt_filler = false;
    for ax in axioms {
        scan(&ax.left, &mut any_card, &mut any_dt_filler);
        scan(&ax.right, &mut any_card, &mut any_dt_filler);
    }
    if !any_card {
        return None;
    }

    let mut direct_dt_ranges: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    let mut empty_range_roles: FxHashSet<&str> = FxHashSet::default();
    fn collect_global_range<'a>(
        c: &'a Concept,
        direct_dt_ranges: &mut FxHashMap<&'a str, Vec<&'a str>>,
        empty_range_roles: &mut FxHashSet<&'a str>,
    ) {
        match c {
            Concept::And(items) => {
                for item in items {
                    collect_global_range(item, direct_dt_ranges, empty_range_roles);
                }
            }
            Concept::Forall(Role::Name(p), filler) => match filler.as_ref() {
                Concept::Bottom => {
                    empty_range_roles.insert(p.as_str());
                }
                Concept::Name(dt) if dt.starts_with("__dt__") => {
                    direct_dt_ranges
                        .entry(p.as_str())
                        .or_default()
                        .push(dt.as_str());
                }
                _ => {}
            },
            _ => {}
        }
    }
    for ax in axioms {
        if ax.kind == crate::json_io::SourceAxiomKind::SubClass && matches!(ax.left, Concept::Top) {
            collect_global_range(&ax.right, &mut direct_dt_ranges, &mut empty_range_roles);
        }
    }
    if !any_dt_filler && direct_dt_ranges.is_empty() && empty_range_roles.is_empty() {
        return None;
    }

    let mut direct_supers: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for &(sub, sup) in role_supers {
        direct_supers.entry(sub).or_default().push(sup);
    }

    let mut dt_cap_cache: FxHashMap<(String, Option<String>), Option<u128>> = FxHashMap::default();
    let mut range_upper_bound = |role: &Role, filler: &Concept| -> Option<u128> {
        let Role::Name(p) = role else {
            return None;
        };
        let filler_dt = match filler {
            Concept::Name(name) if name.starts_with("__dt__") => Some(name.as_str()),
            Concept::Bottom => return Some(0),
            _ => None,
        };
        let key = (p.clone(), filler_dt.map(str::to_string));
        if let Some(&cached) = dt_cap_cache.get(&key) {
            return cached;
        }
        let mut visited: FxHashSet<&str> = FxHashSet::default();
        let mut stack: Vec<&str> = vec![p.as_str()];
        let mut supers: Vec<&str> = Vec::new();
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur) {
                continue;
            }
            supers.push(cur);
            if let Some(sups) = direct_supers.get(cur) {
                for &s in sups {
                    if !visited.contains(s) {
                        stack.push(s);
                    }
                }
            }
        }
        if supers.iter().any(|s| empty_range_roles.contains(s)) {
            dt_cap_cache.insert(key, Some(0));
            return Some(0);
        }
        let mut dt_names: Vec<&str> = Vec::new();
        for s in supers {
            if let Some(rs) = direct_dt_ranges.get(s) {
                dt_names.extend(rs.iter().copied());
            }
        }
        if let Some(f) = filler_dt {
            dt_names.push(f);
        }
        let cap = if dt_names.is_empty() {
            None
        } else {
            super::datatypes::data_range_intersection_upper_bound(&dt_names)
        };
        dt_cap_cache.insert(key, cap);
        cap
    };

    fn rewrite(
        c: &Concept,
        range_upper_bound: &mut impl FnMut(&Role, &Concept) -> Option<u128>,
        changed: &mut bool,
    ) -> Concept {
        match c {
            Concept::Not(b) => Concept::Not(Box::new(rewrite(b, range_upper_bound, changed))),
            Concept::And(cs) => {
                Concept::And(cs.iter().map(|x| rewrite(x, range_upper_bound, changed)).collect())
            }
            Concept::Or(cs) => {
                Concept::Or(cs.iter().map(|x| rewrite(x, range_upper_bound, changed)).collect())
            }
            Concept::Exists(r, f) => {
                Concept::Exists(r.clone(), Box::new(rewrite(f, range_upper_bound, changed)))
            }
            Concept::Forall(r, f) => {
                Concept::Forall(r.clone(), Box::new(rewrite(f, range_upper_bound, changed)))
            }
            Concept::AtLeast(n, r, f) => {
                let nf = rewrite(f, range_upper_bound, changed);
                if *n >= Ontology::MIN_CARDINALITY_FOR_GLOBAL_SIMPLIFY {
                    if let Some(cap) = range_upper_bound(r, &nf) {
                        if (*n as u128) > cap {
                            *changed = true;
                            return Concept::Bottom;
                        }
                    }
                }
                Concept::AtLeast(*n, r.clone(), Box::new(nf))
            }
            Concept::AtMost(n, r, f) => {
                let nf = rewrite(f, range_upper_bound, changed);
                if *n >= Ontology::MIN_CARDINALITY_FOR_GLOBAL_SIMPLIFY {
                    if let Some(cap) = range_upper_bound(r, &nf) {
                        if (*n as u128) >= cap {
                            *changed = true;
                            return Concept::Top;
                        }
                    }
                }
                Concept::AtMost(*n, r.clone(), Box::new(nf))
            }
            other => other.clone(),
        }
    }

    let mut any_changed = false;
    let mut out = Vec::with_capacity(axioms.len());
    for ax in axioms {
        let left = rewrite(&ax.left, &mut range_upper_bound, &mut any_changed);
        let right = rewrite(&ax.right, &mut range_upper_bound, &mut any_changed);
        out.push(crate::json_io::SourceAxiomMeta {
            kind: ax.kind,
            left,
            right,
        });
    }
    if any_changed {
        Some(out)
    } else {
        None
    }
}

#[cfg(test)]
mod datatype_def_tests {
    use crate::frontend::{iri::IriRegistry, parse::parse_axioms};

    #[test]
    fn inline_datatype_definitions_rewrites_complex_nested_ranges_and_refuses_cycles() {
        let _test_env = crate::test_env::read();
        let src = r#"Prefix(:=<http://ex.org/#>)
            Ontology(
                DatatypeDefinition(:Unit DatatypeRestriction(owl:real xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer))
                DatatypeDefinition(:NotUnit DataComplementOf(:Unit))
                SubClassOf(:A DataSomeValuesFrom(:p DataComplementOf(:NotUnit)))
                SubClassOf(:B DataSomeValuesFrom(:p DataIntersectionOf(:Unit xsd:string)))
            )"#;
        let mut reg = IriRegistry::new();
        let mut ont = parse_axioms(&mut reg, src).unwrap();
        ont.inline_datatype_definitions().unwrap();
        let dumped = format!("{:?}", ont.axioms_iter().collect::<Vec<_>>());
        assert!(!dumped.contains(":Unit"), "dangling :Unit in {dumped}");
        assert!(!dumped.contains(":NotUnit"), "dangling :NotUnit in {dumped}");
        assert!(dumped.contains("DataComplementOf(DataComplementOf(DatatypeRestriction"));

        let cyclic = r#"Prefix(:=<http://ex.org/#>)
            Ontology(
                DatatypeDefinition(:D1 DataComplementOf(:D2))
                DatatypeDefinition(:D2 DataUnionOf(:D1 xsd:string))
                SubClassOf(:A DataSomeValuesFrom(:p :D1))
            )"#;
        let mut reg2 = IriRegistry::new();
        let mut ont2 = parse_axioms(&mut reg2, cyclic).unwrap();
        assert!(ont2.inline_datatype_definitions().is_err());
    }
}
