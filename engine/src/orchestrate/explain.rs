//! Bounded source-axiom justifications for named-class entailments.
//!
//! This module deliberately does not instrument the saturation engines.  An
//! explanation request is an opt-in, black-box deletion pass over the original
//! OWL functional-syntax axioms: classify the full source, remove one source
//! axiom, and keep the removal only when KM still entails the query.  Every
//! returned set is therefore revalidated by the automatic production
//! classifier. Forced matrix and manual routes are rejected because they
//! bypass the source-profile semantic-fragment gate.
//!
//! Each returned support is subset-minimal with respect to source axiom
//! occurrences and is reclassified once after minimization. A hitting-set tree
//! enumerates alternatives. If a check budget stops a branch, that unfinished
//! support is discarded; already verified justifications remain explicitly
//! marked as a bounded, incomplete enumeration. This is the same black-box
//! minimisation pattern used by OWL explanation tooling, with deliberately
//! small default bounds because one explanation can require one complete
//! classification per source axiom.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::path::Path;

use serde::Serialize;

use super::tmpfile::TempPath;
use super::{Classification, Config, OrchestrateError};
use crate::frontend::sexpr::{Node, Parser};
use crate::routing::Route;

pub const DEFAULT_MAX_AXIOMS: usize = 256;
pub const DEFAULT_MAX_SOURCE_BYTES: u64 = 8 * 1024 * 1024;
pub const DEFAULT_MAX_JUSTIFICATIONS: usize = 1;

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
#[serde(tag = "type", rename_all = "kebab-case")]
pub enum Query {
    SubClass {
        #[serde(rename = "subClass")]
        sub_class: String,
        #[serde(rename = "superClass")]
        super_class: String,
    },
    Unsatisfiable {
        #[serde(rename = "class")]
        class_iri: String,
    },
    Inconsistent,
}

impl Query {
    /// True iff `self` holds in every OWL 2 DL interpretation (empty ontology).
    /// Only a tautology may ever be returned with an empty justification.
    fn is_tautology(&self, iris: &IriResolver) -> bool {
        match self {
            Query::Inconsistent => false,
            Query::Unsatisfiable { class_iri } => {
                is_bottom_abs(iris.resolve_query(class_iri).as_ref())
            }
            Query::SubClass {
                sub_class,
                super_class,
            } => {
                let sub = iris.resolve_query(sub_class);
                let sup = iris.resolve_query(super_class);
                sub.as_ref() == sup.as_ref()
                    || is_bottom_abs(sub.as_ref())
                    || is_top_abs(sup.as_ref())
            }
        }
    }

    fn entailed_by(&self, classification: &Classification, iris: &IriResolver) -> bool {
        if !classification.consistent {
            // Classical OWL semantics: an inconsistent ontology entails every
            // axiom and makes every class unsatisfiable.
            return true;
        }
        match self {
            Query::Inconsistent => false,
            Query::Unsatisfiable { class_iri } => {
                let target = iris.resolve_query(class_iri);
                is_bottom_abs(target.as_ref())
                    || classification
                        .unsatisfiable
                        .iter()
                        .any(|candidate| candidate.as_str() == target.as_ref())
            }
            Query::SubClass {
                sub_class,
                super_class,
            } => {
                let sub = iris.resolve_query(sub_class);
                let sup = iris.resolve_query(super_class);
                sub.as_ref() == sup.as_ref()
                    || is_bottom_abs(sub.as_ref())
                    || is_top_abs(sup.as_ref())
                    || classification
                        .unsatisfiable
                        .iter()
                        .any(|candidate| candidate.as_str() == sub.as_ref())
                    || classification.subsumptions.iter().any(|pair| {
                        pair[0].as_str() == sub.as_ref() && pair[1].as_str() == sup.as_ref()
                    })
            }
        }
    }
}

struct IriResolver {
    prefixes: BTreeMap<String, String>,
    /// Full IRIs written verbatim in `<...>` in **class** positions of the
    /// post-lenient document whose scheme matches a declared or standard prefix
    /// (such as `Class(<owl:Thing>)` or `Class(<tag:P>)`). Non-class entities
    /// (object/data/annotation properties, individuals, datatypes, SWRL
    /// variables) and axioms dropped by lenient mode never enter this set, so
    /// punned `ObjectProperty(<tag:P>)` or `Variable(<tag:P>)` never hijack a
    /// class query `tag:P`.
    verbatim_class_iris: HashSet<String>,
}

impl Default for IriResolver {
    fn default() -> Self {
        IriResolver {
            prefixes: crate::frontend::iri::standard_prefixes(),
            verbatim_class_iris: HashSet::new(),
        }
    }
}

impl IriResolver {
    fn from_source(text: &str) -> Self {
        let prefixes = crate::frontend::iri::parse_prefixes(text)
            .unwrap_or_else(|_| crate::frontend::iri::standard_prefixes());
        let mut verbatim_class_iris = HashSet::new();
        let mut parser = Parser::new(text);
        while parser.peek().is_some() {
            let Ok(node) = parser.parse() else {
                break;
            };
            if let Node::List("Ontology", args) = node {
                for child in &args {
                    collect_verbatim_class_iris_axiom(child, &prefixes, &mut verbatim_class_iris);
                }
            }
        }
        IriResolver {
            prefixes,
            verbatim_class_iris,
        }
    }

    fn resolve_query<'a>(&self, iri: &'a str) -> Cow<'a, str> {
        let raw = iri.trim();
        if let Some(inner) = raw.strip_prefix('<').and_then(|value| value.strip_suffix('>')) {
            return Cow::Borrowed(inner);
        }
        if self.verbatim_class_iris.contains(raw) {
            return Cow::Borrowed(raw);
        }
        crate::frontend::iri::resolve_token_or_self(raw, &self.prefixes)
    }
}

fn record_verbatim_class_token(
    token: &str,
    prefixes: &BTreeMap<String, String>,
    out: &mut HashSet<String>,
) {
    if let Some(inner) = token.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        if inner
            .split_once(':')
            .is_some_and(|(p, l)| !l.starts_with("//") && prefixes.contains_key(p))
        {
            out.insert(inner.to_owned());
        }
    }
}

fn collect_verbatim_class_iris_expr(
    node: &Node<'_>,
    prefixes: &BTreeMap<String, String>,
    out: &mut HashSet<String>,
) {
    match node {
        Node::Atom(tok) => record_verbatim_class_token(tok, prefixes, out),
        Node::List(head, args) => match *head {
            "ObjectIntersectionOf" | "ObjectUnionOf" => {
                for arg in args {
                    collect_verbatim_class_iris_expr(arg, prefixes, out);
                }
            }
            "ObjectComplementOf" => {
                if let Some(arg) = args.first() {
                    collect_verbatim_class_iris_expr(arg, prefixes, out);
                }
            }
            "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" => {
                if let Some(filler) = args.get(1) {
                    collect_verbatim_class_iris_expr(filler, prefixes, out);
                }
            }
            "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" => {
                if let Some(filler) = args.get(2) {
                    collect_verbatim_class_iris_expr(filler, prefixes, out);
                }
            }
            _ => {}
        },
    }
}

fn collect_verbatim_class_iris_axiom(
    node: &Node<'_>,
    prefixes: &BTreeMap<String, String>,
    out: &mut HashSet<String>,
) {
    let Node::List(head, args) = node else {
        return;
    };
    let ops: Vec<&Node<'_>> = args
        .iter()
        .filter(|arg| arg.head() != Some("Annotation"))
        .collect();
    match *head {
        "Declaration" => {
            if let Some(Node::List("Class", class_args)) = ops.first() {
                if let Some(Node::Atom(tok)) = class_args.first() {
                    record_verbatim_class_token(tok, prefixes, out);
                }
            }
        }
        "SubClassOf" | "EquivalentClasses" | "DisjointClasses" | "DisjointUnion" => {
            for op in ops {
                collect_verbatim_class_iris_expr(op, prefixes, out);
            }
        }
        "ObjectPropertyDomain" | "ObjectPropertyRange" | "DataPropertyDomain" => {
            if let Some(ce) = ops.get(1) {
                collect_verbatim_class_iris_expr(ce, prefixes, out);
            }
        }
        "HasKey" | "ClassAssertion" => {
            if let Some(ce) = ops.first() {
                collect_verbatim_class_iris_expr(ce, prefixes, out);
            }
        }
        "DLSafeRule" => {
            for section in ops {
                if let Node::List("Body" | "Head", atoms) = section {
                    for atom in atoms {
                        if let Node::List("ClassAtom", atom_args) = atom {
                            if let Some(ce) = atom_args.first() {
                                collect_verbatim_class_iris_expr(ce, prefixes, out);
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

fn is_top_abs(abs_iri: &str) -> bool {
    abs_iri == crate::frontend::iri::OWL_THING_IRI
}

fn is_bottom_abs(abs_iri: &str) -> bool {
    abs_iri == crate::frontend::iri::OWL_NOTHING_IRI
}

#[derive(Clone, Debug)]
pub struct Options {
    pub max_axioms: usize,
    /// Includes the initial full-source entailment check.
    pub max_checks: usize,
    pub max_source_bytes: u64,
    pub max_justifications: usize,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            max_axioms: DEFAULT_MAX_AXIOMS,
            // One full-source check, one deletion check per source axiom, and
            // one independent verification of the minimized support.
            max_checks: DEFAULT_MAX_AXIOMS + 2,
            max_source_bytes: DEFAULT_MAX_SOURCE_BYTES,
            max_justifications: DEFAULT_MAX_JUSTIFICATIONS,
        }
    }
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct SourceAxiom {
    /// Stable within one source document: the one-based ontology-child order.
    pub id: String,
    pub ordinal: usize,
    #[serde(rename = "functionalSyntax")]
    pub functional_syntax: String,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Status {
    Entailed,
    NotEntailed,
}

#[derive(Debug, Serialize)]
pub struct Justification {
    #[serde(rename = "axiomCount")]
    pub axiom_count: usize,
    pub verified: bool,
    #[serde(rename = "subsetMinimal")]
    pub subset_minimal: bool,
    pub axioms: Vec<SourceAxiom>,
}

/// Stable, dependency-free protocol for CLI, OWLAPI, and Protégé callers.
#[derive(Debug, Serialize)]
pub struct Report {
    #[serde(rename = "schemaVersion")]
    pub schema_version: u32,
    pub status: Status,
    pub query: Query,
    pub method: &'static str,
    #[serde(rename = "requestedRoute")]
    pub requested_route: String,
    #[serde(rename = "reasonerVersion")]
    pub reasoner_version: &'static str,
    #[serde(rename = "sourceAxiomCount")]
    pub source_axiom_count: usize,
    #[serde(rename = "classificationChecks")]
    pub classification_checks: usize,
    #[serde(rename = "classificationCheckLimit")]
    pub classification_check_limit: usize,
    #[serde(rename = "justificationLimit")]
    pub justification_limit: usize,
    #[serde(rename = "oracleSubsetMinimal")]
    pub oracle_subset_minimal: bool,
    #[serde(rename = "enumerationComplete")]
    pub enumeration_complete: bool,
    #[serde(rename = "limitReached")]
    pub limit_reached: bool,
    #[serde(rename = "checkLimitReached")]
    pub check_limit_reached: bool,
    #[serde(rename = "justificationLimitReached")]
    pub justification_limit_reached: bool,
    #[serde(rename = "prefixDeclarations")]
    pub prefix_declarations: Vec<String>,
    pub justifications: Vec<Justification>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub lenient: Vec<String>,
    pub notes: Vec<&'static str>,
}

#[derive(Debug)]
pub enum ExplainError {
    Io(std::io::Error),
    Parse(String),
    Limit(String),
    UnsafeRoute(String),
    Verification(String),
    Classify(OrchestrateError),
}

impl std::fmt::Display for ExplainError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ExplainError::Io(error) => write!(f, "io: {error}"),
            ExplainError::Parse(error) => write!(f, "functional-syntax parse: {error}"),
            ExplainError::Limit(error) => write!(f, "explanation limit: {error}"),
            ExplainError::UnsafeRoute(route) => write!(
                f,
                "route {route:?} is not an explanation-safe production oracle; use auto"
            ),
            ExplainError::Verification(error) => {
                write!(f, "explanation verification: {error}")
            }
            ExplainError::Classify(error) => write!(f, "classification oracle: {error}"),
        }
    }
}

impl std::error::Error for ExplainError {}

impl From<std::io::Error> for ExplainError {
    fn from(error: std::io::Error) -> Self {
        ExplainError::Io(error)
    }
}

impl From<OrchestrateError> for ExplainError {
    fn from(error: OrchestrateError) -> Self {
        ExplainError::Classify(error)
    }
}

struct SourceDocument {
    top_level: Vec<String>,
    ontology_metadata: Vec<String>,
    /// Logical source axioms used when rendering candidate subsets during
    /// minimisation (with lenient conformance repairs applied, NEVER step-6b
    /// synthetic rewrites).
    axioms: Vec<SourceAxiom>,
    /// Exact original user `SourceAxiom` corresponding 1-to-1 to `axioms[i]`
    /// (same length as `axioms`). Every published justification axiom is taken
    /// from `display_axioms` and verified to be in the original user source.
    display_axioms: Vec<SourceAxiom>,
    /// Declarations and annotation axioms. They have no logical content, so
    /// they stay in every candidate subset and never enter a justification.
    /// Deleting them made the oracle non-monotone: the input check accepts a
    /// subset with no declarations but rejects one that declares some
    /// entities and not another it uses, so the deletion search kept a
    /// declaration and returned a non-minimal superset of another
    /// justification (2026-12-01 justification suite, regression test
    /// `declarations_are_background_not_deletion_candidates`).
    background: Vec<String>,
    /// For each index `i` in `axioms`: if `axioms[i]` is `DatatypeDefinition(D R)`,
    /// holds the resolved IRI of `D`.
    defined_datatype_of: Vec<Option<String>>,
    /// For each index `i` in `axioms`: resolved IRIs of all defined datatypes
    /// referenced by `axioms[i]` (excluding the LHS of `DatatypeDefinition(D R)`).
    used_datatypes_of: Vec<Vec<String>>,
    /// True iff any axiom in `axioms` is a `DatatypeDefinition`.
    has_datatype_defs: bool,
}

/// Ontology children without logical content (OWL 2 structural spec,
/// sections 5.8 and 10.2).
fn is_background_axiom(head: &str) -> bool {
    matches!(
        head,
        "Declaration"
            | "Annotation"
            | "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
    )
}

impl SourceDocument {
    fn parse(text: &str, max_axioms: usize) -> Result<Self, ExplainError> {
        // Count with the existing streaming parser before materialising the
        // small, explanation-only source AST.  Two bare ontology IRI/version
        // tokens are metadata rather than candidate axioms.
        let mut children = 0usize;
        crate::frontend::parse::for_each_ontology_child(text, |_| {
            children = children.saturating_add(1);
            Ok(())
        })
        .map_err(|error| ExplainError::Parse(error.0))?;
        if children > max_axioms.saturating_add(2) {
            return Err(ExplainError::Limit(format!(
                "ontology has at least {} children; --max-axioms is {}",
                children.saturating_sub(2),
                max_axioms
            )));
        }
        Self::parse_sexpr(text, max_axioms, true)
    }

    /// Parse raw user OFN strictly at the s-expression level (skipping
    /// `for_each_ontology_child` / `check_operands` and datatype-def analysis)
    /// so user-source provenance mapping succeeds even when `--lenient` dropped
    /// malformed axioms (such as arity-1 `ObjectUnionOf` / `ObjectIntersectionOf`
    /// / `DifferentIndividuals`) from the repaired document.
    fn parse_raw_for_provenance(text: &str) -> Result<Self, ExplainError> {
        Self::parse_sexpr(text, usize::MAX, false)
    }

    fn parse_sexpr(
        text: &str,
        max_axioms: usize,
        compute_deps: bool,
    ) -> Result<Self, ExplainError> {
        let mut parser = Parser::new(text);
        let mut top_level = Vec::new();
        let mut ontology_metadata = Vec::new();
        let mut axioms = Vec::new();
        let mut background = Vec::new();
        let mut ontology_seen = false;
        while parser.peek().is_some() {
            let node = parser.parse().map_err(ExplainError::Parse)?;
            match &node {
                Node::List("Ontology", args) => {
                    if ontology_seen {
                        return Err(ExplainError::Parse(
                            "multiple Ontology(...) forms are not supported".into(),
                        ));
                    }
                    ontology_seen = true;
                    for (child_index, child) in args.iter().enumerate() {
                        match child {
                            Node::Atom(_) => ontology_metadata.push(render_node(child)),
                            Node::List(head, _) if is_background_axiom(head) => {
                                background.push(render_node(child))
                            }
                            Node::List(_, _) => {
                                let ordinal = child_index + 1;
                                axioms.push(SourceAxiom {
                                    id: format!("ax{ordinal:06}"),
                                    ordinal,
                                    functional_syntax: render_node(child),
                                });
                            }
                        }
                    }
                }
                Node::List("Prefix", _) => top_level.push(render_node(&node)),
                other => {
                    return Err(ExplainError::Parse(format!(
                        "unexpected top-level form outside Ontology(...): {}",
                        render_node(other)
                    )));
                }
            }
        }
        if !ontology_seen {
            return Err(ExplainError::Parse(
                "expected a self-contained Ontology(...) document".into(),
            ));
        }
        if axioms.len() + background.len() > max_axioms {
            return Err(ExplainError::Limit(format!(
                "ontology has {} source axioms; --max-axioms is {}",
                axioms.len() + background.len(),
                max_axioms
            )));
        }
        let (defined_datatype_of, used_datatypes_of, has_datatype_defs) = if compute_deps {
            compute_datatype_def_deps(&top_level, &axioms)
        } else {
            (Vec::new(), Vec::new(), false)
        };
        let display_axioms = axioms.clone();
        Ok(SourceDocument {
            top_level,
            ontology_metadata,
            axioms,
            display_axioms,
            background,
            defined_datatype_of,
            used_datatypes_of,
            has_datatype_defs,
        })
    }

    fn is_datatype_def_mask(&self) -> Vec<bool> {
        self.defined_datatype_of
            .iter()
            .map(Option::is_some)
            .collect()
    }

    /// True iff some active axiom references a defined datatype whose
    /// `DatatypeDefinition` axiom(s) are all inactive. Such a subset is not a
    /// valid OWL 2 DL ontology (would trigger `InvalidOntology`).
    fn has_dangling_datatype_def(&self, active: &[bool]) -> bool {
        if !self.has_datatype_defs {
            return false;
        }
        let active_defs: HashSet<&str> = active
            .iter()
            .zip(&self.defined_datatype_of)
            .filter_map(|(&keep, def)| if keep { def.as_deref() } else { None })
            .collect();
        for (&keep, used) in active.iter().zip(&self.used_datatypes_of) {
            if keep && used.iter().any(|dt| !active_defs.contains(dt.as_str())) {
                return true;
            }
        }
        false
    }

    /// When branching in the hitting-set tree by turning off one axiom, turn
    /// off any active axioms whose referenced defined datatype no longer has an
    /// active `DatatypeDefinition`.
    fn close_omissions(&self, active: &mut [bool]) {
        if !self.has_datatype_defs {
            return;
        }
        loop {
            let active_defs: HashSet<&str> = active
                .iter()
                .zip(&self.defined_datatype_of)
                .filter_map(|(&keep, def)| if keep { def.as_deref() } else { None })
                .collect();
            let mut changed = false;
            for idx in 0..active.len() {
                if active[idx]
                    && self.used_datatypes_of[idx]
                        .iter()
                        .any(|dt| !active_defs.contains(dt.as_str()))
                {
                    active[idx] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn render(&self, active: &[bool]) -> String {
        debug_assert_eq!(active.len(), self.axioms.len());
        let mut out = String::new();
        for item in &self.top_level {
            out.push_str(item);
            out.push('\n');
        }
        out.push_str("Ontology(\n");
        for item in &self.ontology_metadata {
            out.push_str("  ");
            out.push_str(item);
            out.push('\n');
        }
        for item in &self.background {
            out.push_str("  ");
            out.push_str(item);
            out.push('\n');
        }
        for (keep, axiom) in active.iter().zip(&self.axioms) {
            if *keep {
                out.push_str("  ");
                out.push_str(&axiom.functional_syntax);
                out.push('\n');
            }
        }
        out.push_str(")\n");
        out
    }

    /// Render a standalone OWL functional-syntax ontology containing only
    /// `Prefix(...)` declarations, `Declaration(...)` background axioms (no
    /// annotations or other content), and the exact `axioms` of a candidate
    /// justification, for independent self-verification.
    fn render_standalone_justification(
        &self,
        user_background_decls: &[String],
        axioms: &[SourceAxiom],
    ) -> String {
        let mut out = String::new();
        for item in &self.top_level {
            out.push_str(item);
            out.push('\n');
        }
        out.push_str("Ontology(\n");
        for item in &self.ontology_metadata {
            out.push_str("  ");
            out.push_str(item);
            out.push('\n');
        }
        for item in user_background_decls {
            if crate::frontend::sexpr::starts_with_keyword_call(item, "Declaration") {
                out.push_str("  ");
                out.push_str(item);
                out.push('\n');
            }
        }
        for axiom in axioms {
            out.push_str("  ");
            out.push_str(&axiom.functional_syntax);
            out.push('\n');
        }
        out.push_str(")\n");
        out
    }
}

fn record_defined_datatype_token(
    tok: &str,
    prefixes: &BTreeMap<String, String>,
    defined: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    if let Some(iri) = crate::frontend::iri::resolve_token(tok, prefixes) {
        if defined.contains(iri.as_ref()) {
            out.insert(iri.into_owned());
        }
    }
}

/// Record any defined datatype IRI appearing as the datatype suffix of a typed
/// literal (`"..."^^DT`) inside an argument slice.
fn collect_literal_defined_datatypes(
    args: &[&Node<'_>],
    prefixes: &BTreeMap<String, String>,
    defined: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    let mut i = 0usize;
    while i < args.len() {
        if let Some(Node::Atom("^^")) = args.get(i + 1) {
            if let Some(Node::Atom(dt)) = args.get(i + 2) {
                record_defined_datatype_token(dt, prefixes, defined, out);
                i += 3;
                continue;
            }
        }
        i += 1;
    }
}

/// Collect defined datatype IRIs strictly from OWL 2 `DataRange` positions
/// (never from Class, ObjectProperty, DataProperty, Individual, or Variable
/// positions, so valid OWL 2 DL punning never creates spurious dependencies).
fn collect_datatypes_in_data_range(
    node: &Node<'_>,
    prefixes: &BTreeMap<String, String>,
    defined: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    match node {
        Node::Atom(tok) => record_defined_datatype_token(tok, prefixes, defined, out),
        Node::List("DataIntersectionOf" | "DataUnionOf" | "DataComplementOf", args) => {
            for arg in args {
                collect_datatypes_in_data_range(arg, prefixes, defined, out);
            }
        }
        Node::List("DatatypeRestriction", args) => {
            if let Some(first) = args.first() {
                collect_datatypes_in_data_range(first, prefixes, defined, out);
            }
            let refs: Vec<&Node<'_>> = args.iter().skip(1).collect();
            collect_literal_defined_datatypes(&refs, prefixes, defined, out);
        }
        Node::List("DataOneOf", args) => {
            let refs: Vec<&Node<'_>> = args.iter().collect();
            collect_literal_defined_datatypes(&refs, prefixes, defined, out);
        }
        Node::List(_, _) => {}
    }
}

fn collect_used_defined_datatypes(
    node: &Node<'_>,
    prefixes: &BTreeMap<String, String>,
    defined: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    let Node::List(head, args) = node else {
        return;
    };
    if matches!(
        *head,
        "Annotation"
            | "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Declaration"
    ) {
        return;
    }
    let logical: Vec<&Node<'_>> = args
        .iter()
        .filter(|a| a.head() != Some("Annotation"))
        .collect();
    match *head {
        "DatatypeDefinition" => {
            if let Some(range) = logical.get(1) {
                collect_datatypes_in_data_range(range, prefixes, defined, out);
            }
        }
        "DataPropertyRange" => {
            if let Some(range) = logical.get(1) {
                collect_datatypes_in_data_range(range, prefixes, defined, out);
            }
        }
        "DataRangeAtom" => {
            if let Some(range) = logical.first() {
                collect_datatypes_in_data_range(range, prefixes, defined, out);
            }
            if logical.len() > 1 {
                collect_literal_defined_datatypes(&logical[1..], prefixes, defined, out);
            }
        }
        "DataSomeValuesFrom" | "DataAllValuesFrom" => {
            if logical.len() >= 2 {
                if let Some(range) = logical.last() {
                    collect_datatypes_in_data_range(range, prefixes, defined, out);
                }
            }
        }
        "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
            if let Some(range) = logical.get(2) {
                collect_datatypes_in_data_range(range, prefixes, defined, out);
            }
        }
        "DataHasValue"
        | "DataPropertyAssertion"
        | "NegativeDataPropertyAssertion"
        | "DataPropertyAtom"
        | "BuiltInAtom" => {
            collect_literal_defined_datatypes(&logical, prefixes, defined, out);
        }
        "SubClassOf"
        | "EquivalentClasses"
        | "DisjointClasses"
        | "DisjointUnion"
        | "ObjectPropertyDomain"
        | "ObjectPropertyRange"
        | "DataPropertyDomain"
        | "ClassAssertion"
        | "HasKey"
        | "DLSafeRule"
        | "Body"
        | "Head"
        | "ClassAtom"
        | "ObjectIntersectionOf"
        | "ObjectUnionOf"
        | "ObjectComplementOf"
        | "ObjectSomeValuesFrom"
        | "ObjectAllValuesFrom"
        | "ObjectMinCardinality"
        | "ObjectMaxCardinality"
        | "ObjectExactCardinality" => {
            for arg in logical {
                collect_used_defined_datatypes(arg, prefixes, defined, out);
            }
        }
        _ => {}
    }
}

fn compute_datatype_def_deps(
    top_level: &[String],
    axioms: &[SourceAxiom],
) -> (Vec<Option<String>>, Vec<Vec<String>>, bool) {
    let mut header = String::new();
    for p in top_level {
        header.push_str(p);
        header.push('\n');
    }
    let prefixes = crate::frontend::iri::parse_prefixes(&header)
        .unwrap_or_else(|_| crate::frontend::iri::standard_prefixes());
    let mut defined_of: Vec<Option<String>> = vec![None; axioms.len()];
    let mut defined_set: HashSet<String> = HashSet::new();
    for (i, ax) in axioms.iter().enumerate() {
        if !ax.functional_syntax.starts_with("DatatypeDefinition(") {
            continue;
        }
        if let Ok(Node::List("DatatypeDefinition", args)) = Parser::new(&ax.functional_syntax).parse()
        {
            let ops: Vec<&Node<'_>> = args
                .iter()
                .filter(|a| a.head() != Some("Annotation"))
                .collect();
            if let Some(tok) = ops.first().and_then(|n| n.as_atom()) {
                if let Some(iri) = crate::frontend::iri::resolve_token(tok, &prefixes) {
                    let iri_str = iri.into_owned();
                    defined_set.insert(iri_str.clone());
                    defined_of[i] = Some(iri_str);
                }
            }
        }
    }
    if defined_set.is_empty() {
        return (defined_of, vec![Vec::new(); axioms.len()], false);
    }
    let mut used_of: Vec<Vec<String>> = vec![Vec::new(); axioms.len()];
    for (i, ax) in axioms.iter().enumerate() {
        if let Ok(node) = Parser::new(&ax.functional_syntax).parse() {
            let mut used = HashSet::new();
            match &node {
                Node::List("DatatypeDefinition", args) => {
                    let ops: Vec<&Node<'_>> = args
                        .iter()
                        .filter(|a| a.head() != Some("Annotation"))
                        .collect();
                    if let Some(range) = ops.get(1) {
                        collect_used_defined_datatypes(range, &prefixes, &defined_set, &mut used);
                    }
                }
                _ => collect_used_defined_datatypes(&node, &prefixes, &defined_set, &mut used),
            }
            let mut list: Vec<String> = used.into_iter().collect();
            list.sort();
            used_of[i] = list;
        }
    }
    (defined_of, used_of, true)
}

fn render_node_without_annotations(node: &Node<'_>) -> String {
    match node {
        Node::Atom(atom) => (*atom).to_string(),
        Node::List(head, args) => {
            let mut out = String::from(*head);
            out.push('(');
            if *head == "Prefix" && args.iter().all(|a| a.as_atom().is_some()) {
                for arg in args {
                    if let Node::Atom(atom) = arg {
                        out.push_str(atom);
                    }
                }
                out.push(')');
                return out;
            }
            let refs: Vec<&Node<'_>> = args
                .iter()
                .filter(|a| a.head() != Some("Annotation"))
                .collect();
            let mut index = 0usize;
            let mut first = true;
            while index < refs.len() {
                if !first {
                    out.push(' ');
                }
                first = false;
                if let Some((glued, used)) = crate::frontend::parse::glue_literal(&refs, index) {
                    out.push_str(&glued);
                    index += used;
                    continue;
                }
                out.push_str(&render_node_without_annotations(refs[index]));
                index += 1;
            }
            out.push(')');
            out
        }
    }
}

fn replace_exact_tokens(text: &str, renames: &[(String, String)]) -> String {
    if renames.is_empty() {
        return text.to_string();
    }
    let map: BTreeMap<&str, &str> = renames
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let base = text.as_ptr() as usize;
    let mut edits: Vec<(usize, usize, &str)> = Vec::new();
    for tok in crate::frontend::sexpr::tokens(text) {
        if let Some(&repl) = map.get(tok) {
            let start = tok.as_ptr() as usize - base;
            edits.push((start, start + tok.len(), repl));
        }
    }
    if edits.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len() + 32 * edits.len());
    let mut copied = 0usize;
    for (start, end, repl) in edits {
        out.push_str(&text[copied..start]);
        out.push_str(repl);
        copied = end;
    }
    out.push_str(&text[copied..]);
    out
}

fn canonicalize_raw_axiom_for_explain_match(
    raw_axiom_text: &str,
    prep: &crate::frontend::lenient::ExplainPreparedSource,
    prefixes: &BTreeMap<String, String>,
) -> String {
    let mut cur = if prep.stripped_annotations {
        match Parser::new(raw_axiom_text).parse() {
            Ok(node) => render_node_without_annotations(&node),
            Err(_) => raw_axiom_text.to_string(),
        }
    } else {
        raw_axiom_text.to_string()
    };
    if prep.repaired_pattern_tildes {
        cur = crate::frontend::lenient::repair_pattern_tildes_in_axiom(&cur, prefixes);
    }
    if !prep.bnode_renames.is_empty() {
        cur = replace_exact_tokens(&cur, &prep.bnode_renames);
    }
    if !prep.skolem_renames.is_empty() {
        cur = replace_exact_tokens(&cur, &prep.skolem_renames);
    }
    match Parser::new(&cur).parse() {
        Ok(node) => render_node(&node),
        Err(_) => cur,
    }
}

/// Map every axiom in `repaired` back to a unique verbatim user `SourceAxiom`
/// in `raw`. Refuses with `ExplainError::Verification` if any rewritten axiom
/// cannot be traced back to an actual user axiom (R6).
fn map_repaired_to_user_axioms(
    raw: &SourceDocument,
    repaired: &SourceDocument,
    prep: &crate::frontend::lenient::ExplainPreparedSource,
) -> Result<Vec<SourceAxiom>, ExplainError> {
    let mut header = String::new();
    for p in &raw.top_level {
        header.push_str(p);
        header.push('\n');
    }
    let prefixes = crate::frontend::iri::parse_prefixes(&header)
        .unwrap_or_else(|_| crate::frontend::iri::standard_prefixes());
    let raw_canon: Vec<String> = raw
        .axioms
        .iter()
        .map(|ax| canonicalize_raw_axiom_for_explain_match(&ax.functional_syntax, prep, &prefixes))
        .collect();
    let mut used = vec![false; raw.axioms.len()];
    let mut mapped = Vec::with_capacity(repaired.axioms.len());
    let mut cursor = 0usize;
    for rep in &repaired.axioms {
        let mut found: Option<usize> = None;
        for idx in cursor..raw.axioms.len() {
            if !used[idx]
                && (raw.axioms[idx].functional_syntax == rep.functional_syntax
                    || raw_canon[idx] == rep.functional_syntax)
            {
                found = Some(idx);
                cursor = idx + 1;
                break;
            }
        }
        if found.is_none() {
            for idx in 0..cursor.min(raw.axioms.len()) {
                if !used[idx]
                    && (raw.axioms[idx].functional_syntax == rep.functional_syntax
                        || raw_canon[idx] == rep.functional_syntax)
                {
                    found = Some(idx);
                    break;
                }
            }
        }
        let Some(raw_idx) = found else {
            return Err(ExplainError::Verification(format!(
                "refused rewritten axiom not present in user source: {}",
                rep.functional_syntax
            )));
        };
        used[raw_idx] = true;
        mapped.push(raw.axioms[raw_idx].clone());
    }
    Ok(mapped)
}

/// Canonical functional-syntax spelling of one zero-copy parser node.  The
/// source ordinal and this spelling are sufficient for an OWLAPI caller to map
/// a returned explanation back to its flattened input ontology.
fn render_node(node: &Node<'_>) -> String {
    match node {
        Node::Atom(atom) => (*atom).to_string(),
        Node::List(head, args) => {
            let mut out = String::from(*head);
            out.push('(');
            if *head == "Prefix" && args.iter().all(|a| a.as_atom().is_some()) {
                for arg in args {
                    if let Node::Atom(atom) = arg {
                        out.push_str(atom);
                    }
                }
                out.push(')');
                return out;
            }
            let refs: Vec<&Node<'_>> = args.iter().collect();
            let mut index = 0usize;
            let mut first = true;
            while index < refs.len() {
                if !first {
                    out.push(' ');
                }
                first = false;
                if let Some((glued, used)) = crate::frontend::parse::glue_literal(&refs, index) {
                    out.push_str(&glued);
                    index += used;
                    continue;
                }
                out.push_str(&render_node(refs[index]));
                index += 1;
            }
            out.push(')');
            out
        }
    }
}

struct Enumeration {
    entailed: bool,
    justifications: Vec<Vec<bool>>,
    checks: usize,
    enumeration_complete: bool,
    check_limit_reached: bool,
    justification_limit_reached: bool,
}

fn checked<F>(
    active: &[bool],
    checks: &mut usize,
    max_checks: usize,
    oracle: &mut F,
) -> Result<Option<bool>, ExplainError>
where
    F: FnMut(&[bool]) -> Result<bool, ExplainError>,
{
    if *checks >= max_checks {
        return Ok(None);
    }
    *checks += 1;
    oracle(active).map(Some)
}

/// Minimise one known-entailing candidate under a monotone entailment oracle.
///
/// Small supports keep the simple deterministic one-axiom deletion order.
/// For a large source, delta debugging first removes entailing chunks and
/// increases the partition granularity only when no whole chunk is removable.
/// Reaching singleton chunks proves one-deletion minimality; monotonicity then
/// makes that subset-minimal.  Sparse justifications in large ontologies need
/// logarithmically many successful chunk removals instead of one complete
/// classification per source axiom.
fn minimise<F>(
    candidate: &[bool],
    is_dt_def: &[bool],
    subset_refused: Option<&std::cell::Cell<bool>>,
    checks: &mut usize,
    max_checks: usize,
    oracle: &mut F,
) -> Result<Option<Vec<bool>>, ExplainError>
where
    F: FnMut(&[bool]) -> Result<bool, ExplainError>,
{
    let mut active = candidate.to_vec();
    let has_dt_defs = is_dt_def.iter().any(|&b| b);
    let active_count = active.iter().filter(|present| **present).count();
    if active_count <= 32 {
        // Delete non-DatatypeDefinition axioms before DatatypeDefinition axioms
        // so removing a user of a defined datatype frees its definition for
        // removal in the second pass (S2a). Only repeat if an earlier deletion
        // hit `OutOfFragment` (e.g. an unsupported SWRL rule that was removed
        // later in the same pass); normal ontologies take a single pass.
        loop {
            if let Some(flag) = subset_refused {
                flag.set(false);
            }
            let mut removed_any = false;
            for index in 0..active.len() {
                if !active[index] || (has_dt_defs && is_dt_def[index]) {
                    continue;
                }
                active[index] = false;
                let Some(entailed) = checked(&active, checks, max_checks, oracle)? else {
                    return Ok(None);
                };
                if entailed {
                    removed_any = true;
                } else {
                    active[index] = true;
                }
            }
            let saw_refusal = subset_refused.is_some_and(|f| f.get());
            if !removed_any || !saw_refusal {
                break;
            }
        }
        if has_dt_defs {
            loop {
                let mut removed_any = false;
                for index in 0..active.len() {
                    if !active[index] || !is_dt_def[index] {
                        continue;
                    }
                    active[index] = false;
                    let Some(entailed) = checked(&active, checks, max_checks, oracle)? else {
                        return Ok(None);
                    };
                    if entailed {
                        removed_any = true;
                    } else {
                        active[index] = true;
                    }
                }
                if !removed_any {
                    break;
                }
            }
        }
        return Ok(Some(active));
    }

    if let Some(flag) = subset_refused {
        flag.set(false);
    }
    let mut granularity = 2usize;
    loop {
        let indices: Vec<usize> = active
            .iter()
            .enumerate()
            .filter_map(|(index, present)| present.then_some(index))
            .collect();
        if indices.is_empty() {
            return Ok(Some(active));
        }
        let chunk_size = indices.len().div_ceil(granularity);
        let mut removed_chunk = false;
        for chunk in indices.chunks(chunk_size) {
            let mut trial = active.clone();
            for index in chunk {
                trial[*index] = false;
            }
            let Some(entailed) = checked(&trial, checks, max_checks, oracle)? else {
                return Ok(None);
            };
            if entailed {
                active = trial;
                granularity = granularity.saturating_sub(1).max(2);
                removed_chunk = true;
                break;
            }
        }
        if removed_chunk {
            continue;
        }
        if granularity >= indices.len() {
            break;
        }
        granularity = (granularity * 2).min(indices.len());
    }
    if subset_refused.is_some_and(|f| f.get()) {
        // A chunk trial hit OutOfFragment before a later chunk removed the
        // unsupported axiom; run a final singleton pass over remaining axioms.
        loop {
            if let Some(flag) = subset_refused {
                flag.set(false);
            }
            let mut removed_any = false;
            for index in 0..active.len() {
                if !active[index] || (has_dt_defs && is_dt_def[index]) {
                    continue;
                }
                active[index] = false;
                let Some(entailed) = checked(&active, checks, max_checks, oracle)? else {
                    return Ok(None);
                };
                if entailed {
                    removed_any = true;
                } else {
                    active[index] = true;
                }
            }
            if !removed_any {
                break;
            }
        }
    }
    if has_dt_defs {
        // Final cleanup pass over remaining DatatypeDefinition axioms after
        // delta debugging removed their users in later chunks.
        loop {
            let mut removed_any = false;
            for index in 0..active.len() {
                if !active[index] || !is_dt_def[index] {
                    continue;
                }
                active[index] = false;
                let Some(entailed) = checked(&active, checks, max_checks, oracle)? else {
                    return Ok(None);
                };
                if entailed {
                    removed_any = true;
                } else {
                    active[index] = true;
                }
            }
            if !removed_any {
                break;
            }
        }
    }
    Ok(Some(active))
}

#[cfg(test)]
fn enumerate<F>(
    axiom_count: usize,
    max_checks: usize,
    max_justifications: usize,
    oracle: F,
) -> Result<Enumeration, ExplainError>
where
    F: FnMut(&[bool]) -> Result<bool, ExplainError>,
{
    let is_dt_def = vec![false; axiom_count];
    enumerate_with_deps(
        axiom_count,
        &is_dt_def,
        None,
        None,
        max_checks,
        max_justifications,
        oracle,
        |_| {},
    )
}

fn enumerate_with_deps<F, C>(
    axiom_count: usize,
    is_dt_def: &[bool],
    initial_check: Option<(bool, usize)>,
    subset_refused: Option<&std::cell::Cell<bool>>,
    max_checks: usize,
    max_justifications: usize,
    mut oracle: F,
    mut close_child: C,
) -> Result<Enumeration, ExplainError>
where
    F: FnMut(&[bool]) -> Result<bool, ExplainError>,
    C: FnMut(&mut [bool]),
{
    let full = vec![true; axiom_count];
    let (initially_entailed, mut checks) = match initial_check {
        Some((entailed, used_checks)) => (entailed, used_checks),
        None => {
            let mut checks = 0usize;
            let entailed = checked(&full, &mut checks, max_checks, &mut oracle)?
                .expect("max_checks is validated before enumeration");
            (entailed, checks)
        }
    };
    if !initially_entailed {
        return Ok(Enumeration {
            entailed: false,
            justifications: Vec::new(),
            checks,
            enumeration_complete: true,
            check_limit_reached: false,
            justification_limit_reached: false,
        });
    }

    let mut queue = VecDeque::from([(full.clone(), true)]);
    let mut seen_candidates = HashSet::from([full]);
    let mut seen_justifications = HashSet::new();
    let mut justifications = Vec::new();
    let mut check_limit_reached = false;
    let mut justification_limit_reached = false;

    'search: while let Some((candidate, known_entailed)) = queue.pop_front() {
        if justifications.len() >= max_justifications {
            justification_limit_reached = true;
            break;
        }
        if !known_entailed {
            let Some(entailed) = checked(&candidate, &mut checks, max_checks, &mut oracle)? else {
                check_limit_reached = true;
                break;
            };
            if !entailed {
                continue;
            }
        }

        let Some(active) = minimise(
            &candidate,
            is_dt_def,
            subset_refused,
            &mut checks,
            max_checks,
            &mut oracle,
        )?
        else {
            check_limit_reached = true;
            break 'search;
        };

        // Deliberately bypass any cached branch verdict. This exact final set
        // must be reclassified before it is exposed as a justification.
        let Some(verified) = checked(&active, &mut checks, max_checks, &mut oracle)? else {
            check_limit_reached = true;
            break;
        };
        if !verified {
            return Err(ExplainError::Verification(
                "the minimized source set did not reproduce its entailment".into(),
            ));
        }

        if seen_justifications.insert(active.clone()) {
            justifications.push(active.clone());
        }

        // A different minimal support must omit at least one axiom from this
        // support. Accumulated omissions in `candidate` form the hitting-set
        // tree path; duplicate candidates are discarded deterministically.
        for (index, present) in active.iter().enumerate() {
            if *present {
                let mut child = candidate.clone();
                child[index] = false;
                close_child(&mut child);
                if seen_candidates.insert(child.clone()) {
                    queue.push_back((child, false));
                }
            }
        }
    }

    // With a monotone oracle no support strictly contains another. KM's
    // oracle is a full classification per subset; should it ever fail to be
    // monotone, a strict superset of another returned support is not
    // subset-minimal and is withheld rather than published as minimal.
    drop_strict_supersets(&mut justifications);
    let enumeration_complete =
        queue.is_empty() && !check_limit_reached && !justification_limit_reached;
    Ok(Enumeration {
        entailed: true,
        justifications,
        checks,
        enumeration_complete,
        check_limit_reached,
        justification_limit_reached,
    })
}

/// Remove every support that strictly contains another returned support.
fn drop_strict_supersets(supports: &mut Vec<Vec<bool>>) {
    let snapshot = supports.clone();
    supports.retain(|support| {
        !snapshot.iter().any(|other| {
            other != support && other.iter().zip(support).all(|(o, s)| !*o || *s)
        })
    });
}

pub fn explain(
    cfg: &Config,
    ontology: &Path,
    query: Query,
    options: &Options,
    requested_route: Route,
) -> Result<Report, ExplainError> {
    // A checked classification of each subset does not certify extraction,
    // minimality or enumeration of the final explanation result.
    if super::classification_check::enabled() || super::finite_cover_check::enabled() {
        return Err(ExplainError::Classify(OrchestrateError::OutOfFragment(
            "Strict classification checking does not certify explanation results; no answer published".into(),
        )));
    }
    // Check before reading the source or creating any candidate. A library
    // caller must not be able to bypass the CLI's production-oracle boundary.
    if !requested_route.is_explanation_safe() {
        return Err(ExplainError::UnsafeRoute(
            requested_route.as_str().to_string(),
        ));
    }

    // Enforce the typed API contract too. A caller may have constructed `cfg`
    // while a manual or measurement route was ambient; each candidate must
    // nevertheless enter `classify` through the automatic semantic gate. The
    // guard restores the caller's process environment when extraction ends.
    let _environment_guard = crate::routing::EnvironmentGuard::capture();
    std::env::set_var("KM_ROUTE", Route::Auto.as_str());

    if options.max_axioms == 0 {
        return Err(ExplainError::Limit(
            "--max-axioms must be greater than zero".into(),
        ));
    }
    if options.max_checks == 0 {
        return Err(ExplainError::Limit(
            "--max-checks must be greater than zero".into(),
        ));
    }
    if options.max_justifications == 0 {
        return Err(ExplainError::Limit(
            "--max-justifications must be greater than zero".into(),
        ));
    }
    let source_size = std::fs::metadata(ontology)?.len();
    if source_size > options.max_source_bytes {
        return Err(ExplainError::Limit(format!(
            "source is {source_size} bytes; --max-source-bytes is {}",
            options.max_source_bytes
        )));
    }
    // Prepare the user's source once (preserving exact user axioms) and run
    // the exact same validation + classification retry ladder as `km classify`
    // (including `KM_LENIENT_SKIP_OPT_REWRITES` and `DROP_BUILTIN_RULES_ENV`)
    // so `explain` and `classify` always share ONE code path and never disagree.
    let prepared_input = super::input::prepare_as_written(ontology)?;
    let raw_ofn = std::fs::read_to_string(prepared_input.path())?;
    if raw_ofn.len() as u64 > options.max_source_bytes {
        return Err(ExplainError::Limit(format!(
            "prepared functional source is {} bytes; --max-source-bytes is {}",
            raw_ofn.len(),
            options.max_source_bytes
        )));
    }
    let (mut abbrev, _) = super::prepare_and_validate_user_source(ontology)?;

    // Fast-fail `--max-axioms` before invoking the full classifier whenever no
    // second-attempt built-in rule / foreign-datatype assertion drop can reduce
    // the axiom count below the limit.
    let may_drop_builtin_rules = crate::frontend::lenient::enabled()
        && crate::frontend::conformance::tolerate::full_repair()
        && (raw_ofn.contains("BuiltInAtom")
            || raw_ofn.contains("DataPropertyAtom")
            || raw_ofn.contains("DataPropertyAssertion"));
    if !may_drop_builtin_rules {
        let pre_prep = crate::frontend::lenient::prepare_user_source_for_explain(&raw_ofn)
            .map_err(|e| ExplainError::Classify(OrchestrateError::from_conformance(e)))?;
        let _ = SourceDocument::parse(&pre_prep.text, options.max_axioms)?;
    }

    // Every candidate subset written below is serialized OWL functional syntax,
    // regardless of the original input syntax or any user `--format` flag.
    // Restore the caller's `KM_INPUT_FORMAT` on exit so library callers and
    // unit tests in the same process are never polluted.
    struct InputFormatGuard(Option<std::ffi::OsString>);
    impl Drop for InputFormatGuard {
        fn drop(&mut self) {
            match &self.0 {
                Some(prev) => std::env::set_var("KM_INPUT_FORMAT", prev),
                None => std::env::remove_var("KM_INPUT_FORMAT"),
            }
        }
    }
    let _input_format_guard = InputFormatGuard(std::env::var_os("KM_INPUT_FORMAT"));

    // Run full-ontology classification first through the exact production retry
    // ladder so we know (a) whether the query is entailed, (b) whether
    // `DROP_BUILTIN_RULES_ENV` was needed (e.g. DMDSONT), and (c) the exact
    // lenient warnings emitted by `km classify --lenient`.
    let (full_evidence, used_drop_builtin_rules) =
        super::classify_with_evidence_and_retries_detailed(cfg, ontology, false, Some(&mut abbrev))?;
    let lenient_notes = crate::frontend::lenient::published_notes();
    let _builtin_drop_guard = used_drop_builtin_rules.then(super::BuiltinRulesDropped::set);

    let full_class = &full_evidence.classification;
    let full_consistency_only =
        matches!(query, Query::Inconsistent) && full_evidence.consistency_certified;
    if full_class.dropped != 0 && !full_consistency_only && full_class.consistent {
        return Err(ExplainError::Classify(OrchestrateError::OutOfFragment(
            format!(
                "classification dropped {} clause(s) for the ontology",
                full_class.dropped
            ),
        )));
    }

    // Build `SourceDocument` from user-axiom-preserving lenient preparation
    // (NEVER step-6b synthetic rewrites like `value_blind`) and map every kept
    // axiom back to its exact original user axiom in `raw_ofn` (R6).
    let explain_prep = crate::frontend::lenient::prepare_user_source_for_explain(&raw_ofn)
        .map_err(|e| ExplainError::Classify(OrchestrateError::from_conformance(e)))?;
    if explain_prep.text.len() as u64 > options.max_source_bytes {
        return Err(ExplainError::Limit(format!(
            "prepared functional source is {} bytes; --max-source-bytes is {}",
            explain_prep.text.len(),
            options.max_source_bytes
        )));
    }
    let iri_resolver = IriResolver::from_source(&explain_prep.text);
    let initially_entailed = query.entailed_by(full_class, &iri_resolver);

    std::env::set_var("KM_INPUT_FORMAT", "functional");
    let mut document = SourceDocument::parse(&explain_prep.text, options.max_axioms)?;
    let raw_doc = SourceDocument::parse_raw_for_provenance(&raw_ofn)?;
    let user_background_decls: Vec<String> = if crate::frontend::lenient::enabled() {
        let skolem_iris: HashSet<&str> = explain_prep
            .skolem_renames
            .iter()
            .map(|(_, iri)| iri.as_str())
            .collect();
        document
            .background
            .iter()
            .filter(|decl| !skolem_iris.iter().any(|iri| decl.contains(iri)))
            .cloned()
            .collect()
    } else {
        raw_doc.background.clone()
    };
    let user_axiom_set: HashSet<String> = raw_doc
        .axioms
        .iter()
        .map(|ax| ax.functional_syntax.clone())
        .collect();
    if crate::frontend::lenient::enabled() {
        document.display_axioms = map_repaired_to_user_axioms(&raw_doc, &document, &explain_prep)?;
    }
    drop(raw_doc);
    drop(raw_ofn);
    drop(explain_prep);

    let candidate = TempPath::new(".explain.ofn");
    let subset_out_of_fragment = std::cell::Cell::new(false);
    let last_invalid_subset = std::cell::Cell::new(false);
    let last_undecided_subset = std::cell::Cell::new(false);
    let verify_candidate = |source_text: String, allow_invalid_subset: bool| -> Result<bool, ExplainError> {
        last_invalid_subset.set(false);
        last_undecided_subset.set(false);
        std::fs::write(candidate.path(), source_text)?;
        let evidence = match super::classify_with_evidence_and_retries(
            cfg,
            candidate.path(),
            false,
            None,
        ) {
            Ok(evidence) => evidence,
            Err(OrchestrateError::InvalidOntology(_)) if allow_invalid_subset => {
                last_invalid_subset.set(true);
                return Ok(false);
            }
            Err(OrchestrateError::OutOfFragment(_)) if allow_invalid_subset => {
                subset_out_of_fragment.set(true);
                last_undecided_subset.set(true);
                return Ok(false);
            }
            Err(error) => return Err(ExplainError::Classify(error)),
        };
        let classification = evidence.classification;
        let consistency_only_certificate =
            matches!(query, Query::Inconsistent) && evidence.consistency_certified;
        if classification.dropped != 0 && !consistency_only_certificate && classification.consistent {
            return Err(ExplainError::Classify(OrchestrateError::OutOfFragment(
                format!(
                    "classification dropped {} clause(s) for an explanation candidate",
                    classification.dropped
                ),
            )));
        }
        Ok(query.entailed_by(&classification, &iri_resolver))
    };

    let is_dt_def = document.is_datatype_def_mask();
    let enumeration = enumerate_with_deps(
        document.axioms.len(),
        &is_dt_def,
        Some((initially_entailed, 1)),
        Some(&subset_out_of_fragment),
        options.max_checks,
        options.max_justifications,
        |active| {
            if document.has_dangling_datatype_def(active) {
                return Ok(false);
            }
            verify_candidate(document.render(active), true)
        },
        |child| document.close_omissions(child),
    )?;

    let notes = vec![
        "The justification is validated by KM's classification oracle, not by an independent proof checker.",
        "Every returned support was minimized and then reclassified as an exact source subset.",
        "Subset minimality and enumeration are relative to source axiom occurrences and KM's automatic production policy.",
        "Only self-contained OWL ontologies and named-class subclass, unsatisfiability, or inconsistency queries are supported.",
    ];
    let (status, justifications) = if enumeration.entailed {
        let mut verified_justifications: Vec<Justification> =
            Vec::with_capacity(enumeration.justifications.len());
        let mut seen_verified: HashSet<Vec<usize>> = HashSet::new();
        for active in &enumeration.justifications {
            let mut axioms: Vec<SourceAxiom> = active
                .iter()
                .zip(&document.display_axioms)
                .filter_map(|(active, axiom)| active.then_some(axiom.clone()))
                .collect();
            if axioms.is_empty() && !query.is_tautology(&iri_resolver) {
                return Err(ExplainError::Verification(
                    "refused empty justification for a non-tautological query".into(),
                ));
            }
            for ax in &axioms {
                if !user_axiom_set.contains(&ax.functional_syntax) {
                    return Err(ExplainError::Verification(format!(
                        "refused justification axiom not present in user source: {}",
                        ax.functional_syntax
                    )));
                }
            }
            let standalone =
                document.render_standalone_justification(&user_background_decls, &axioms);
            if !verify_candidate(standalone, false)? {
                return Err(ExplainError::Verification(
                    "self-check failed: standalone justification does not entail the query".into(),
                ));
            }
            // Verify subset minimality directly on the standalone justification by
            // removing each axiom in turn. `subsetMinimal: true` is ONLY set when
            // every single-axiom removal has been confirmed non-entailing (or
            // syntactically requires a remaining DatatypeDefinition in OWL 2 DL);
            // any undecided (`OutOfFragment`) or unexpected invalid-subset error
            // sets `subsetMinimal: false`.
            let mut subset_minimal = true;
            let mut shrunk = false;
            let mut idx = 0usize;
            while idx < axioms.len() {
                let mut without = Vec::with_capacity(axioms.len() - 1);
                without.extend_from_slice(&axioms[..idx]);
                without.extend_from_slice(&axioms[idx + 1..]);
                let candidate_without =
                    document.render_standalone_justification(&user_background_decls, &without);
                match verify_candidate(candidate_without, true) {
                    Ok(true) => {
                        axioms = without;
                        shrunk = true;
                        idx = 0;
                    }
                    Ok(false) => {
                        if last_undecided_subset.get() {
                            subset_minimal = false;
                            break;
                        }
                        if last_invalid_subset.get() {
                            let mut without_mask = vec![false; document.axioms.len()];
                            for kept in &without {
                                if let Some(pos) = document
                                    .display_axioms
                                    .iter()
                                    .position(|a| a.ordinal == kept.ordinal)
                                {
                                    without_mask[pos] = true;
                                }
                            }
                            if !document.has_dangling_datatype_def(&without_mask) {
                                subset_minimal = false;
                                break;
                            }
                        }
                        idx += 1;
                    }
                    Err(_) => {
                        subset_minimal = false;
                        break;
                    }
                }
            }
            if shrunk {
                if axioms.is_empty() && !query.is_tautology(&iri_resolver) {
                    return Err(ExplainError::Verification(
                        "refused empty justification for a non-tautological query".into(),
                    ));
                }
                let recheck =
                    document.render_standalone_justification(&user_background_decls, &axioms);
                if !verify_candidate(recheck, false)? {
                    return Err(ExplainError::Verification(
                        "self-check failed: shrunk standalone justification does not entail the query"
                            .into(),
                    ));
                }
            }
            let key: Vec<usize> = axioms.iter().map(|ax| ax.ordinal).collect();
            if seen_verified.insert(key) {
                verified_justifications.push(Justification {
                    axiom_count: axioms.len(),
                    verified: true,
                    subset_minimal,
                    axioms,
                });
            }
        }
        // Drop any strict superset if shrinking produced a subset of another justification.
        if verified_justifications.len() > 1 {
            let ord_sets: Vec<HashSet<usize>> = verified_justifications
                .iter()
                .map(|j| j.axioms.iter().map(|ax| ax.ordinal).collect())
                .collect();
            let keep: Vec<bool> = (0..verified_justifications.len())
                .map(|i| {
                    !ord_sets.iter().enumerate().any(|(j, other)| {
                        j != i && other.len() < ord_sets[i].len() && other.is_subset(&ord_sets[i])
                    })
                })
                .collect();
            let mut idx = 0usize;
            verified_justifications.retain(|_| {
                let k = keep[idx];
                idx += 1;
                k
            });
        }
        (Status::Entailed, verified_justifications)
    } else {
        (Status::NotEntailed, Vec::new())
    };
    let oracle_subset_minimal = !justifications.is_empty()
        && justifications
            .iter()
            .all(|justification| justification.verified && justification.subset_minimal);
    let limit_reached = enumeration.check_limit_reached || enumeration.justification_limit_reached;
    let prefix_declarations = document
        .top_level
        .iter()
        .filter(|item| crate::frontend::sexpr::starts_with_keyword_call(item, "Prefix"))
        .cloned()
        .collect();

    crate::frontend::lenient::set_published_notes(lenient_notes.clone());
    Ok(Report {
        schema_version: 2,
        status,
        query,
        method: "black-box-hitting-set-source-axiom-deletion",
        requested_route: requested_route.as_str().to_string(),
        reasoner_version: env!("CARGO_PKG_VERSION"),
        source_axiom_count: document.axioms.len() + document.background.len(),
        classification_checks: enumeration.checks,
        classification_check_limit: options.max_checks,
        justification_limit: options.max_justifications,
        oracle_subset_minimal,
        enumeration_complete: enumeration.enumeration_complete,
        limit_reached,
        check_limit_reached: enumeration.check_limit_reached,
        justification_limit_reached: enumeration.justification_limit_reached,
        prefix_declarations,
        justifications,
        lenient: lenient_notes,
        notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_publication_api_refuses_explanations_before_input() {
        let _lock = crate::test_env::write();
        let _general = crate::test_env::EnvVar::remove("KM_CLASSIFICATION_CHECK");
        let _cover = crate::test_env::EnvVar::remove("KM_FINITE_COVER_CHECK");
        let cfg = Config::from_env();
        let missing = TempPath::new("-never-read-explanation.ofn");
        for flag in ["KM_CLASSIFICATION_CHECK", "KM_FINITE_COVER_CHECK"] {
            let _enabled = crate::test_env::EnvVar::set(flag, "1");
            for query in [Query::Inconsistent, Query::Unsatisfiable { class_iri: "urn:A".into() },
                Query::SubClass { sub_class: "urn:A".into(), super_class: "urn:B".into() }] {
                let error = explain(&cfg, missing.path(), query, &Options::default(), Route::Auto).unwrap_err();
                assert!(matches!(error, ExplainError::Classify(OrchestrateError::OutOfFragment(reason))
                    if reason.contains("explanation results") && reason.contains("no answer published")));
            }
        }
    }

    #[test]
    fn strict_publication_api_mode_off_preserves_explanation() {
        let _lock = crate::test_env::write();
        let _general = crate::test_env::EnvVar::set("KM_CLASSIFICATION_CHECK", "0");
        let _cover = crate::test_env::EnvVar::set("KM_FINITE_COVER_CHECK", "0");
        let file = TempPath::new("-mode-off-explanation.ofn");
        std::fs::write(file.path(), "Ontology()\n").unwrap();
        let answer = explain(&Config::from_env(), file.path(), Query::Inconsistent,
            &Options::default(), Route::Auto).unwrap();
        assert!(matches!(answer.status, Status::NotEntailed));
        assert!(answer.justifications.is_empty());
        assert_eq!(answer.classification_checks, 1);
    }


    #[test]
    fn source_document_round_trip_keeps_axioms_and_literal_suffixes() {
        let _test_env = crate::test_env::write();
        let text = r#"
Prefix(:=<http://example.org/>)
Ontology(<http://example.org/o>
  Declaration(Class(:A))
  DataPropertyAssertion(:p :a "5"^^<http://www.w3.org/2001/XMLSchema#integer>)
  SubClassOf(:A :B)
)
"#;
        let document = SourceDocument::parse(text, 8).expect("source parses");
        assert_eq!(document.axioms.len(), 2);
        assert_eq!(document.background, vec!["Declaration(Class(:A))".to_string()]);
        let rendered = document.render(&[false, true]);
        assert!(rendered.contains("Declaration(Class(:A))"));
        assert!(!rendered.contains("DataPropertyAssertion"));
        assert!(rendered.contains("SubClassOf(:A :B)"));
        let rendered = document.render(&[true, true]);
        assert!(rendered.contains("\"5\"^^<http://www.w3.org/2001/XMLSchema#integer>"));
        SourceDocument::parse(&rendered, 8).expect("rendered subset parses");
    }

    #[test]
    fn declarations_are_background_not_deletion_candidates() {
        let _test_env = crate::test_env::write();
        let text = r#"
Prefix(:=<http://example.org/>)
Ontology(
  Declaration(Class(:A))
  AnnotationAssertion(<http://www.w3.org/2000/01/rdf-schema#label> :A "a")
  SubClassOf(:A :B)
)
"#;
        let document = SourceDocument::parse(text, 8).expect("source parses");
        assert_eq!(document.axioms.len(), 1);
        assert_eq!(document.axioms[0].functional_syntax, "SubClassOf(:A :B)");
        assert_eq!(document.axioms[0].ordinal, 3);
        assert_eq!(document.background.len(), 2);
        let rendered = document.render(&[false]);
        assert!(rendered.contains("Declaration(Class(:A))"));
        assert!(!rendered.contains("SubClassOf"));
        // The limit still counts every source axiom, declarations included.
        assert!(matches!(
            SourceDocument::parse(text, 2),
            Err(ExplainError::Limit(_))
        ));
    }

    #[test]
    fn strict_superset_supports_are_withheld() {
        let _test_env = crate::test_env::write();
        let mut supports = vec![
            vec![true, true, true, false],
            vec![false, true, true, false],
            vec![true, false, false, true],
        ];
        drop_strict_supersets(&mut supports);
        assert_eq!(
            supports,
            vec![vec![false, true, true, false], vec![true, false, false, true]]
        );
    }

    #[test]
    fn deletion_returns_one_verified_subset_minimal_support() {
        let _test_env = crate::test_env::write();
        // Query follows from (0 and 1); axiom 2 is noise.  The monotone oracle
        // models an entailment check without running a reasoner in this unit.
        let result = enumerate(3, 8, 1, |active| Ok(active[0] && active[1])).unwrap();
        assert!(result.entailed);
        assert_eq!(result.justifications, vec![vec![true, true, false]]);
        assert_eq!(result.checks, 5);
        assert!(!result.check_limit_reached);
        assert!(result.justification_limit_reached);
        assert!(!result.enumeration_complete);
    }

    #[test]
    fn hitting_set_tree_finds_two_distinct_minimal_supports() {
        let _test_env = crate::test_env::write();
        let result = enumerate(5, 64, 2, |active| {
            Ok((active[0] && active[1]) || (active[2] && active[3]))
        })
        .unwrap();
        assert!(result.entailed);
        assert_eq!(result.justifications.len(), 2);
        assert!(result
            .justifications
            .contains(&vec![true, true, false, false, false]));
        assert!(result
            .justifications
            .contains(&vec![false, false, true, true, false]));
        assert!(result.justification_limit_reached);
        assert!(!result.enumeration_complete);
    }

    #[test]
    fn sparse_large_support_is_minimised_without_a_linear_oracle_budget() {
        let _test_env = crate::test_env::write();
        let result = enumerate(4_096, 96, 1, |active| Ok(active[17] && active[4_000])).unwrap();
        assert!(result.entailed);
        assert_eq!(result.justifications.len(), 1);
        let support = &result.justifications[0];
        assert_eq!(support.iter().filter(|present| **present).count(), 2);
        assert!(support[17]);
        assert!(support[4_000]);
        assert!(result.checks < 80, "checks={}", result.checks);
        assert!(!result.check_limit_reached);
    }

    #[test]
    fn unfinished_minimization_is_not_returned_when_check_budget_ends() {
        let _test_env = crate::test_env::write();
        let result = enumerate(3, 2, 1, |_active| Ok(true)).unwrap();
        assert!(result.entailed);
        assert!(result.justifications.is_empty());
        assert_eq!(result.checks, 2);
        assert!(result.check_limit_reached);
        assert!(!result.enumeration_complete);
    }

    #[test]
    fn tautology_has_one_verified_empty_justification() {
        let _test_env = crate::test_env::write();
        let result = enumerate(2, 8, 1, |_active| Ok(true)).unwrap();
        assert!(result.entailed);
        assert_eq!(result.justifications, vec![vec![false, false]]);
        assert!(result.enumeration_complete);
        assert!(!result.check_limit_reached);
        assert!(!result.justification_limit_reached);
    }

    #[test]
    fn query_recognises_taxonomy_unsat_and_owl_tautologies() {
        let _test_env = crate::test_env::write();
        let iris = IriResolver::default();
        let classification = Classification {
            approximate: None,
            consistent: true,
            subsumptions: vec![["http://e/A".into(), "http://e/B".into()]],
            unsatisfiable: vec!["http://e/U".into()],
            dropped: 0,
        };
        assert!(Query::SubClass {
            sub_class: "<http://e/A>".into(),
            super_class: "http://e/B".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::SubClass {
            sub_class: "http://e/U".into(),
            super_class: "http://e/Anything".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::Unsatisfiable {
            class_iri: "http://e/U".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::SubClass {
            sub_class: "http://e/Fresh".into(),
            super_class: "owl:Thing".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(!Query::Inconsistent.entailed_by(&classification, &iris));
    }

    #[test]
    fn query_resolves_source_prefixes_without_local_name_matching() {
        let _test_env = crate::test_env::write();
        let iris = IriResolver::from_source(
            "Prefix( : = <http://example.org/> )\nPrefix(other:=<http://other.example/>)\nOntology(Declaration(Class(:A)) Declaration(Class(:B)))",
        );
        let classification = Classification {
            approximate: None,
            consistent: true,
            subsumptions: vec![["http://example.org/A".into(), "http://example.org/B".into()]],
            unsatisfiable: Vec::new(),
            dropped: 0,
        };
        assert!(Query::SubClass {
            sub_class: "http://example.org/A".into(),
            super_class: "http://example.org/B".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::SubClass {
            sub_class: ":A".into(),
            super_class: ":B".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(!Query::SubClass {
            sub_class: "http://other.example/A".into(),
            super_class: "http://example.org/B".into(),
        }
        .entailed_by(&classification, &iris));
    }

    #[test]
    fn query_isolates_verbatim_user_owl_and_prefixed_full_iris() {
        let _test_env = crate::test_env::write();
        let iris = IriResolver::from_source(
            "Prefix(tag:=<http://ex.org/w19#>)\nOntology(Declaration(Class(<tag:P>)) Declaration(Class(tag:P)) Declaration(Class(<owl:Thing>)) Declaration(Class(<owl:Nothing>)) Declaration(Class(<http://ex.org/A>)))",
        );
        let classification = Classification {
            approximate: None,
            consistent: true,
            subsumptions: Vec::new(),
            unsatisfiable: vec!["tag:P".into()],
            dropped: 0,
        };
        // A24-4a: satisfiable http://ex.org/w19#P is not entailed unsatisfiable by <tag:P>.
        assert!(!Query::Unsatisfiable {
            class_iri: "http://ex.org/w19#P".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::Unsatisfiable {
            class_iri: "tag:P".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::Unsatisfiable {
            class_iri: "<tag:P>".into(),
        }
        .entailed_by(&classification, &iris));
        // A24-4b: user <owl:Thing> and <owl:Nothing> are not OWL tautologies.
        assert!(!Query::SubClass {
            sub_class: "http://ex.org/A".into(),
            super_class: "owl:Thing".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(!Query::SubClass {
            sub_class: "owl:Nothing".into(),
            super_class: "http://ex.org/A".into(),
        }
        .entailed_by(&classification, &iris));
        // Real OWL built-ins by full IRI remain tautologies.
        assert!(Query::SubClass {
            sub_class: "http://ex.org/A".into(),
            super_class: "http://www.w3.org/2002/07/owl#Thing".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::SubClass {
            sub_class: "http://www.w3.org/2002/07/owl#Nothing".into(),
            super_class: "http://ex.org/A".into(),
        }
        .entailed_by(&classification, &iris));
    }

    #[test]
    fn non_class_verbatim_full_iris_do_not_hijack_prefixed_class_queries() {
        let _test_env = crate::test_env::write();
        // D2a/D2b: <tag:P> appears as ObjectProperty and SWRL Variable, never as Class.
        let iris = IriResolver::from_source(
            "Prefix(tag:=<http://ex.org/d02#>)\n\
             Ontology(\n\
               Declaration(Class(tag:P))\n\
               Declaration(ObjectProperty(<tag:P>))\n\
               Declaration(NamedIndividual(<tag:Q>))\n\
               SubClassOf(tag:P owl:Nothing)\n\
               DLSafeRule(Body(ClassAtom(tag:P Variable(<tag:P>))) Head(ClassAtom(tag:P Variable(<tag:P>))))\n\
             )",
        );
        let classification = Classification {
            approximate: None,
            consistent: true,
            subsumptions: Vec::new(),
            unsatisfiable: vec!["http://ex.org/d02#P".into()],
            dropped: 0,
        };
        assert!(Query::Unsatisfiable {
            class_iri: "tag:P".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(Query::Unsatisfiable {
            class_iri: "http://ex.org/d02#P".into(),
        }
        .entailed_by(&classification, &iris));
        assert!(!Query::Unsatisfiable {
            class_iri: "<tag:P>".into(),
        }
        .entailed_by(&classification, &iris));
    }

    #[test]
    fn inconsistent_ontology_entails_every_supported_query() {
        let _test_env = crate::test_env::write();
        let iris = IriResolver::default();
        let classification = Classification {
            approximate: None,
            consistent: false,
            subsumptions: Vec::new(),
            unsatisfiable: Vec::new(),
            dropped: 0,
        };
        assert!(Query::Inconsistent.entailed_by(&classification, &iris));
        assert!(Query::SubClass {
            sub_class: "http://e/A".into(),
            super_class: "http://e/B".into(),
        }
        .entailed_by(&classification, &iris));
    }

    #[test]
    fn api_rejects_a_forced_measurement_route_before_reading_source() {
        let _test_env = crate::test_env::write();
        let config = Config::from_env();
        let error = explain(
            &config,
            Path::new("/path-is-never-read.ofn"),
            Query::Inconsistent,
            &Options::default(),
            Route::HtQo,
        )
        .unwrap_err();
        assert!(matches!(error, ExplainError::UnsafeRoute(route) if route == "ht_qo"));
    }

    #[test]
    fn bottom_glyph_is_not_treated_as_owl_nothing() {
        let _test_env = crate::test_env::read();
        assert!(!is_bottom_abs("⊥"));
        assert!(is_bottom_abs(crate::frontend::iri::OWL_NOTHING_IRI));
        let iris = IriResolver::from_source(
            "Prefix(:=<http://ex.org/d2#>)\nOntology(<http://ex.org/d2> Declaration(Class(<⊥>)) Declaration(Class(:B)))",
        );
        let empty_cons = Classification {
            approximate: None,
            consistent: true,
            subsumptions: Vec::new(),
            unsatisfiable: Vec::new(),
            dropped: 0,
        };
        for q in [
            Query::Unsatisfiable {
                class_iri: "⊥".into(),
            },
            Query::Unsatisfiable {
                class_iri: "<⊥>".into(),
            },
            Query::SubClass {
                sub_class: "⊥".into(),
                super_class: ":B".into(),
            },
            Query::SubClass {
                sub_class: "<⊥>".into(),
                super_class: ":B".into(),
            },
        ] {
            assert!(!q.is_tautology(&iris), "must not be tautology: {q:?}");
            assert!(!q.entailed_by(&empty_cons, &iris), "must not be entailed: {q:?}");
        }
    }

    #[test]
    fn datatype_definition_deps_and_minimization_never_leave_dangling_def() {
        let _test_env = crate::test_env::read();
        let src = "\
Prefix(:=<http://ex.org/d1#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/d1>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Datatype(:SmallInt))
  Declaration(DataProperty(:p))
  DatatypeDefinition(:SmallInt DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer))
  DataPropertyRange(:p :SmallInt)
  SubClassOf(:A :B)
)";
        let doc = SourceDocument::parse(src, 16).expect("parse");
        assert_eq!(doc.axioms.len(), 3);
        assert!(doc.has_datatype_defs);
        assert!(doc.has_dangling_datatype_def(&[false, true, true]));
        assert!(!doc.has_dangling_datatype_def(&[false, false, true]));
        assert!(!doc.has_dangling_datatype_def(&[true, true, true]));

        let is_dt_def = doc.is_datatype_def_mask();
        assert_eq!(is_dt_def, vec![true, false, false]);
        // Oracle rejects any dangling DatatypeDefinition and checks axiom 2.
        let res = enumerate_with_deps(
            3,
            &is_dt_def,
            None,
            None,
            16,
            1,
            |active| {
                assert!(!doc.has_dangling_datatype_def(active), "must never evaluate dangling subset");
                Ok(active[2])
            },
            |child| doc.close_omissions(child),
        )
        .expect("enumerate");
        assert!(res.entailed);
        assert_eq!(res.justifications, vec![vec![false, false, true]]);
    }

    #[test]
    fn map_repaired_to_user_axioms_maps_back_and_refuses_synthetic() {
        let _test_env = crate::test_env::read();
        let raw_src = "\
Prefix(:=<http://ex.org/d5#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://ex.org/d5>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyDomain(Annotation(rdfs:comment \"d\") :p owl:Nothing)
  DataPropertyAssertion(:p :a \"hello\")
)";
        let raw_doc = SourceDocument::parse(raw_src, 16).unwrap();
        let prep = crate::frontend::lenient::ExplainPreparedSource {
            text: "\
Prefix(:=<http://ex.org/d5#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://ex.org/d5>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyDomain(:p owl:Nothing)
  DataPropertyAssertion(:p :a \"hello\")
)"
            .into(),
            bnode_renames: Vec::new(),
            skolem_renames: Vec::new(),
            repaired_pattern_tildes: false,
            stripped_annotations: true,
        };
        let rep_doc = SourceDocument::parse(&prep.text, 16).unwrap();
        let mapped = map_repaired_to_user_axioms(&raw_doc, &rep_doc, &prep).unwrap();
        assert_eq!(mapped.len(), 2);
        assert!(mapped[0].functional_syntax.contains("Annotation(rdfs:comment"));
        assert_eq!(mapped[1].functional_syntax, "DataPropertyAssertion(:p :a \"hello\")");

        // Synthetic axiom not present in user source must be refused cleanly.
        let synthetic_doc = SourceDocument::parse(
            "Prefix(:=<http://ex.org/d5#>)\nOntology(ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :a))",
            16,
        )
        .unwrap();
        assert!(matches!(
            map_repaired_to_user_axioms(&raw_doc, &synthetic_doc, &prep),
            Err(ExplainError::Verification(_))
        ));
    }

    #[test]
    fn datatype_definition_deps_ignores_punned_non_datatype_positions() {
        let _test_env = crate::test_env::read();
        // e01/e02/e03: `:X` is a defined Datatype punned as Individual,
        // ObjectProperty, DataProperty, and Class. None of those positions
        // reference `:X` as a DataRange, so omitting DatatypeDefinition(:X ...)
        // must NOT be treated as a dangling datatype dependency.
        let src = "\
Prefix(:=<http://ex.org/w#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w>
  Declaration(Datatype(:X))
  Declaration(NamedIndividual(:X))
  Declaration(ObjectProperty(:X))
  Declaration(DataProperty(:X))
  Declaration(Class(:X))
  Declaration(Class(:A))
  Declaration(Class(:B))
  DatatypeDefinition(:X DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer))
  ClassAssertion(:A :X)
  SubClassOf(:A ObjectSomeValuesFrom(:X :B))
  SubClassOf(:A DataSomeValuesFrom(:X xsd:string))
  DataPropertyDomain(:X :B)
  SubClassOf(:X :B)
  SubClassOf(:A DataSomeValuesFrom(:X :X))
)";
        let doc = SourceDocument::parse(src, 32).expect("parse");
        assert_eq!(doc.axioms.len(), 7);
        assert!(doc.used_datatypes_of[0].is_empty(), "DatatypeDefinition LHS");
        assert!(doc.used_datatypes_of[1].is_empty(), "ClassAssertion individual pun");
        assert!(doc.used_datatypes_of[2].is_empty(), "ObjectSomeValuesFrom OP pun");
        assert!(doc.used_datatypes_of[3].is_empty(), "DataSomeValuesFrom DP pun");
        assert!(doc.used_datatypes_of[4].is_empty(), "DataPropertyDomain DP pun");
        assert!(doc.used_datatypes_of[5].is_empty(), "SubClassOf Class pun");
        assert_eq!(
            doc.used_datatypes_of[6],
            vec!["http://ex.org/w#X".to_string()],
            "DataSomeValuesFrom DataRange position MUST depend on :X"
        );
    }
}
