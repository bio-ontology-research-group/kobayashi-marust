//! Sound ABox datatype-clash precheck.
//!
//! Detects two asserted-data clashes that entail global inconsistency, both
//! invisible to the CB engine (it drops individuals and over-approximates
//! datatypes as opaque concepts):
//!
//! 1. **Range violation**: `DataPropertyRange(P, D)` with
//!    `DataPropertyAssertion(P, a, lit)` where `lit`'s value provably lies
//!    outside `D`'s value space. The witness case is ore_ont_8941: range
//!    `xsd:string` with language-tagged literals (`"x"@de` is an
//!    `rdf:PlainLiteral` pair, never an `xsd:string` value).
//! 2. **Functional clash**: `FunctionalDataProperty(P)` with two assertions on
//!    one individual whose literals provably denote distinct values.
//!
//! Conservative and sound: a clash is reported only when the two value spaces
//! (rule 1) or the two values (rule 2) are provably disjoint/distinct under the
//! OWL 2 datatype map. Datatypes outside the XSD/rdf/rdfs namespaces, lexical
//! forms we do not canonicalise, and `rdfs:Literal`/`rdf:PlainLiteral` ranges
//! never participate. Range and functional constraints are inherited through
//! `SubDataPropertyOf` (transitively): `P ⊑ Q` makes every `P`-assertion a
//! `Q`-assertion.
//!
//! Like `abox_consistency`, this never touches the `IriRegistry`, so internal
//! name assignment is byte-identical with or without the check. Atoms are
//! borrowed from the document text (zero copies); a cap on retained assertions
//! bounds memory and degrades to "no clash found" (incomplete, never unsound).

// Membership/lookup tables; iteration order is per-process random as before.
type HashMap<K, V> = crate::fxhash::FxHashMap<K, V>;
type HashSet<T> = crate::fxhash::FxHashSet<T>;

use super::parse::strip_annotations;
use super::sexpr::Node;

/// Retain at most this many data assertions; beyond it the check degrades to
/// "not detected" rather than growing without bound on assertion-heavy inputs.
const ASSERTION_CAP: usize = 10_000_000;

/// Pairwise-disjoint value-space families of the OWL 2 datatype map. `dateTime`
/// covers `dateTimeStamp`; the string family covers the `xsd:string`-derived
/// types; the decimal family covers the integer tower. `xsd:float`,
/// `xsd:double` and `xsd:decimal` are pairwise disjoint in OWL 2 (unlike XSD).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Family {
    Str,
    LangString,
    Decimal,
    Float,
    Double,
    Boolean,
    DateTime,
    AnyUri,
    HexBinary,
    Base64Binary,
    XmlLiteral,
}

const XSD_IRI: &str = "http://www.w3.org/2001/XMLSchema#";
const RDF_IRI: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
const RDFS_IRI: &str = "http://www.w3.org/2000/01/rdf-schema#";

/// Family of a datatype token (`xsd:int` or a full `<...XMLSchema#int>` IRI).
/// `None` for unknown datatypes AND for the top-like ranges
/// (`rdfs:Literal`, `rdf:PlainLiteral`), neither of which may ever clash.
fn dtype_family(tok: &str) -> Option<Family> {
    let raw = tok.trim();
    let local = if let Some(inner) = raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        if let Some(rest) = inner.strip_prefix(XSD_IRI) {
            rest
        } else if let Some(rest) = inner.strip_prefix(RDF_IRI) {
            return match rest {
                "XMLLiteral" => Some(Family::XmlLiteral),
                _ => None,
            };
        } else if inner.starts_with(RDFS_IRI) {
            return None;
        } else {
            return None;
        }
    } else if let Some(rest) = raw.strip_prefix("xsd:") {
        rest
    } else if let Some(rest) = raw.strip_prefix("rdf:") {
        return match rest {
            "XMLLiteral" => Some(Family::XmlLiteral),
            // `rdf:PlainLiteral` contains the strings and the language-tagged
            // strings. `rdf:langString` is not in the OWL 2 datatype map: as a
            // range or as the datatype of a typed literal it is an unknown
            // datatype (free), never a family that can clash (issue #15).
            _ => None,
        };
    } else if raw.starts_with("rdfs:") {
        return None;
    } else {
        return None;
    };
    match local {
        "string" | "normalizedString" | "token" | "language" | "Name" | "NCName" | "NMTOKEN" => {
            Some(Family::Str)
        }
        "decimal" | "integer" | "nonNegativeInteger" | "nonPositiveInteger" | "negativeInteger"
        | "positiveInteger" | "long" | "int" | "short" | "byte" | "unsignedLong"
        | "unsignedInt" | "unsignedShort" | "unsignedByte" => Some(Family::Decimal),
        "float" => Some(Family::Float),
        "double" => Some(Family::Double),
        "boolean" => Some(Family::Boolean),
        "dateTime" | "dateTimeStamp" => Some(Family::DateTime),
        "anyURI" => Some(Family::AnyUri),
        "hexBinary" => Some(Family::HexBinary),
        "base64Binary" => Some(Family::Base64Binary),
        _ => None,
    }
}

fn dtype_local(tok: &str) -> Option<&str> {
    let raw = tok.trim();
    if let Some(inner) = raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        inner
            .strip_prefix(XSD_IRI)
            .or_else(|| inner.strip_prefix(RDF_IRI))
            .or_else(|| inner.strip_prefix(RDFS_IRI))
    } else {
        raw.strip_prefix("xsd:")
            .or_else(|| raw.strip_prefix("rdf:"))
            .or_else(|| raw.strip_prefix("rdfs:"))
    }
}

/// Suffix of a parsed string literal (`@lang` or `^^ dt`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LitSuffix<'a> {
    Lang(&'a str),
    Datatype(&'a str),
}

impl LitSuffix<'_> {
    fn format_value(token: &str, suffix: Option<Self>) -> String {
        match suffix {
            None => format!("__dt__val__{token}"),
            Some(LitSuffix::Lang(lang)) => format!("__dt__val__{token}@{lang}"),
            Some(LitSuffix::Datatype(dt)) => format!("__dt__val__{token}^^{dt}"),
        }
    }
}

/// A literal split into lexical form and tag.
#[derive(Debug)]
enum Lit<'a> {
    Plain(&'a str),          // "lex" == "lex"^^xsd:string in OWL 2
    Lang(&'a str, &'a str),  // (lex, lang)
    Typed(&'a str, &'a str), // (lex, datatype token)
}

/// Parse a trailing literal `(quoted_tok, optional @lang / ^^dt)` starting at
/// `args[start]`, requiring that no extra tokens follow the literal.
fn parse_trailing_literal<'a>(
    args: &[&Node<'a>],
    start: usize,
) -> Option<(&'a str, Option<LitSuffix<'a>>)> {
    let l = args.get(start)?.as_atom()?;
    match args.len().checked_sub(start)? {
        1 => Some((l, None)),
        2 => {
            let s = args[start + 1].as_atom()?;
            if let Some(lang) = s.strip_prefix('@').filter(|t| !t.is_empty()) {
                Some((l, Some(LitSuffix::Lang(lang))))
            } else if let Some(dt) = s.strip_prefix("^^").filter(|d| !d.is_empty()) {
                Some((l, Some(LitSuffix::Datatype(dt))))
            } else {
                None
            }
        }
        3 if args[start + 1].as_atom() == Some("^^") => args[start + 2]
            .as_atom()
            .filter(|d| !d.is_empty())
            .map(|d| (l, Some(LitSuffix::Datatype(d)))),
        _ => None,
    }
}

fn parse_lit<'b>(tok: &'b str, suffix: Option<LitSuffix<'b>>) -> Option<Lit<'b>> {
    if tok.len() < 2 || !tok.starts_with('"') || !tok.ends_with('"') {
        return None;
    }
    let lex = &tok[1..tok.len() - 1];
    match suffix {
        None => Some(Lit::Plain(lex)),
        Some(LitSuffix::Datatype(dt)) => Some(Lit::Typed(lex, dt)),
        Some(LitSuffix::Lang(lang)) => Some(Lit::Lang(lex, lang)),
    }
}

fn lit_family(l: &Lit) -> Option<Family> {
    match l {
        Lit::Plain(_) => Some(Family::Str),
        Lit::Lang(..) => Some(Family::LangString),
        Lit::Typed(_, dt) => dtype_family(dt),
    }
}

/// Unescape the two escapes of the functional syntax (`\"` and `\\`).
fn unescape(lex: &str) -> String {
    let mut out = String::with_capacity(lex.len());
    let mut esc = false;
    for c in lex.chars() {
        if esc {
            out.push(c);
            esc = false;
        } else if c == '\\' {
            esc = true;
        } else {
            out.push(c);
        }
    }
    out
}

/// Canonical decimal representation (`sign`, integer digits, fraction digits)
/// or `None` when the lexical form is not plain decimal syntax.
fn canon_decimal(lex: &str) -> Option<(bool, String, String)> {
    let s = lex.trim();
    let (neg, digits) = match s.strip_prefix('-') {
        Some(d) => (true, d),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let (int, frac) = match digits.split_once('.') {
        Some((a, b)) => (a, b),
        None => (digits, ""),
    };
    if int.is_empty() && frac.is_empty() {
        return None;
    }
    if !int.chars().all(|c| c.is_ascii_digit()) || !frac.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let int_c = int.trim_start_matches('0').to_string();
    let frac_c = frac.trim_end_matches('0').to_string();
    let neg_c = neg && !(int_c.is_empty() && frac_c.is_empty()); // -0 == 0
    Some((neg_c, int_c, frac_c))
}

/// Prove that a literal denotes a value in a declared atomic datatype.
///
/// This is intentionally smaller than the clash check: failure to prove
/// membership rejects the omission certificate. The integer tower is checked
/// against its lexical/value restrictions; the other supported atomic types
/// require the literal's own datatype to match the range exactly.
fn provably_in_datatype(lit: &Lit<'_>, range: &str) -> bool {
    let range_local = match dtype_local(range) {
        Some(local) => local,
        None => return false,
    };
    // rdfs:Literal is the top datatype in the OWL 2 datatype map.
    if range_local == "Literal" {
        return true;
    }
    let (lex, literal_local) = match lit {
        Lit::Plain(lex) => (*lex, "string"),
        Lit::Lang(_, _) => return range_local == "Literal" || range_local == "PlainLiteral",
        Lit::Typed(lex, datatype) => match dtype_local(datatype) {
            Some(local) => (*lex, local),
            None => return false,
        },
    };
    if literal_local != range_local {
        return false;
    }
    match range_local {
        "string" => true,
        "integer" | "long" | "int" | "short" | "byte" | "nonNegativeInteger"
        | "nonPositiveInteger" | "negativeInteger" | "positiveInteger" | "unsignedLong"
        | "unsignedInt" | "unsignedShort" | "unsignedByte" => {
            let (negative, integer, fraction) = match canon_decimal(lex) {
                Some(value) => value,
                None => return false,
            };
            if !fraction.is_empty() {
                return false;
            }
            let zero = integer.is_empty();
            match range_local {
                "positiveInteger" => !negative && !zero,
                "negativeInteger" => negative && !zero,
                "nonNegativeInteger" | "unsignedLong" | "unsignedInt" | "unsignedShort"
                | "unsignedByte" => !negative,
                "nonPositiveInteger" => negative || zero,
                _ => true,
            }
        }
        // Add lexical validators here as needed. Unknown or unchecked atomic
        // datatypes fail closed.
        _ => false,
    }
}

/// `true` only when the two literals PROVABLY denote distinct values.
fn provably_distinct(a: &Lit, b: &Lit) -> bool {
    let (fa, fb) = match (lit_family(a), lit_family(b)) {
        (Some(x), Some(y)) => (x, y),
        _ => return false,
    };
    if fa != fb {
        return true; // families are pairwise disjoint
    }
    match (a, b) {
        // string family: value == lexical form only for xsd:string itself
        // (derived types like xsd:token whitespace-collapse); compare only
        // when both are plain/xsd:string.
        (Lit::Plain(x) | Lit::Typed(x, _), Lit::Plain(y) | Lit::Typed(y, _))
            if fa == Family::Str =>
        {
            let xs = is_plain_string(a) && is_plain_string(b);
            xs && unescape(x) != unescape(y)
        }
        (Lit::Lang(x, lx), Lit::Lang(y, ly)) => {
            // language tags compare case-insensitively
            let same_lang = lx.eq_ignore_ascii_case(ly);
            !same_lang || unescape(x) != unescape(y)
        }
        (Lit::Typed(x, _), Lit::Typed(y, _)) if fa == Family::Decimal => {
            match (canon_decimal(x), canon_decimal(y)) {
                (Some(cx), Some(cy)) => cx != cy,
                _ => false,
            }
        }
        (Lit::Typed(x, _), Lit::Typed(y, _)) if fa == Family::Boolean => {
            let norm = |v: &str| match v.trim() {
                "true" | "1" => Some(true),
                "false" | "0" => Some(false),
                _ => None,
            };
            matches!((norm(x), norm(y)), (Some(p), Some(q)) if p != q)
        }
        _ => false,
    }
}

fn is_plain_string(l: &Lit) -> bool {
    match l {
        Lit::Plain(_) => true,
        Lit::Typed(_, dt) => {
            let raw = dt.trim();
            raw == "xsd:string"
                || raw
                    .strip_prefix('<')
                    .and_then(|s| s.strip_suffix('>'))
                    .and_then(|inner| inner.strip_prefix(XSD_IRI))
                    == Some("string")
        }
        Lit::Lang(..) => false,
    }
}

fn is_top_data_property(property: &str) -> bool {
    let raw = property.trim();
    raw == "owl:topDataProperty"
        || raw == "<http://www.w3.org/2002/07/owl#topDataProperty>"
}

fn is_bottom_data_property(property: &str) -> bool {
    let raw = property.trim();
    raw == "owl:bottomDataProperty"
        || raw == "<http://www.w3.org/2002/07/owl#bottomDataProperty>"
}

fn is_bottom_object_property(property: &str) -> bool {
    let raw = property.trim();
    raw == "owl:bottomObjectProperty"
        || raw == "<http://www.w3.org/2002/07/owl#bottomObjectProperty>"
}

fn is_nothing_class(class: &str) -> bool {
    let raw = class.trim();
    raw == "owl:Nothing" || raw == "<http://www.w3.org/2002/07/owl#Nothing>"
}

/// Union-find over interned individual ids (path-halving).
struct Uf {
    parent: Vec<u32>,
}

impl Uf {
    fn new(n: usize) -> Uf {
        Uf {
            parent: (0..n as u32).collect(),
        }
    }
    fn find(&mut self, mut x: u32) -> u32 {
        while self.parent[x as usize] != x {
            let g = self.parent[self.parent[x as usize] as usize];
            self.parent[x as usize] = g;
            x = g;
        }
        x
    }
    fn union(&mut self, a: u32, b: u32) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        self.parent[ra as usize] = rb;
        true
    }
}

/// Bail-out bounds for the ground merge fixpoint: past these the check
/// degrades to the merge-free rules (incomplete, never unsound).
const MERGE_EDGE_CAP: usize = 400_000;
const MERGE_IND_CAP: usize = 200_000;
const MERGE_ITER_CAP: usize = 64;

#[derive(Default)]
pub struct DataAbox<'a> {
    /// property token -> declared range datatype tokens (conjunctive)
    ranges: HashMap<&'a str, Vec<&'a str>>,
    /// Complete, exact value enumerations, conjunctive across range axioms.
    finite_ranges: HashMap<&'a str, Vec<Vec<String>>>,
    /// User datatypes whose `DatatypeDefinition` is a provably empty range.
    empty_datatypes: HashSet<&'a str>,
    /// property token -> named domain classes (conjunctive)
    domains: HashMap<&'a str, Vec<&'a str>>,
    functional: HashSet<&'a str>,
    /// SubDataPropertyOf edges: sub -> direct supers
    supers: HashMap<&'a str, Vec<&'a str>>,
    /// (property, individual, literal-token, optional suffix `@lang`/`^^ dt`)
    assertions: Vec<(&'a str, &'a str, &'a str, Option<LitSuffix<'a>>)>,
    /// positive `ClassAssertion(DataHasValue(p, v), a)` assertions (consulted only
    /// for datatype-agnostic identical-literal clashes, never for assertion omission).
    has_value_assertions: Vec<(&'a str, &'a str, &'a str, Option<LitSuffix<'a>>)>,
    /// negative data assertions: `(property, individual, literal-token, optional suffix)`
    neg_assertions: Vec<(&'a str, &'a str, &'a str, Option<LitSuffix<'a>>)>,
    /// `DisjointDataProperties` groups
    disjoint_data: Vec<Vec<&'a str>>,
    /// data at-most-1 constraints from `C ⊑ ≤1 P` / `C ⊑ =1 P` (class, prop)
    dmax1: Vec<(&'a str, &'a str)>,
    // ---- ground object-level data for ≤1-driven individual merging ----
    /// object role assertions (prop, src, dst)
    pub(super) oedges: Vec<(&'a str, &'a str, &'a str)>,
    symmetric: HashSet<&'a str>,
    /// `InverseObjectProperties(P, Q)` pairs
    inverses: Vec<(&'a str, &'a str)>,
    /// simple `SubObjectPropertyOf`: sub -> direct supers
    osupers: HashMap<&'a str, Vec<&'a str>>,
    /// object at-most-1 constraints (class token, role); class `""` means ⊤
    omax1: Vec<(&'a str, &'a str)>,
    /// named class assertions (class, individual)
    pub(super) cassert: Vec<(&'a str, &'a str)>,
    /// named `SubClassOf` edges: sub -> direct supers
    csupers: HashMap<&'a str, Vec<&'a str>>,
    odomain: HashMap<&'a str, Vec<&'a str>>,
    orange: HashMap<&'a str, Vec<&'a str>>,
    /// `DifferentIndividuals` groups
    pub(super) diffs: Vec<Vec<&'a str>>,
    /// `SameIndividual` pairs
    pub(super) sames: Vec<(&'a str, &'a str)>,
    overflow: bool,
    /// Data properties occurring in constructors that the omission certificate
    /// does not model. Assertions on unrelated properties remain admissible.
    unsupported_properties: HashSet<&'a str>,
    /// A data constructor whose affected property cannot be isolated.
    global_omission_unsafe: bool,
}

/// Record the properties affected by data constructors that are not represented
/// by `DataAbox`. Returns `true` when the constructor cannot be isolated to a
/// property, in which case no positive assertion can be certified redundant.
fn unsupported_data_constraints<'a>(node: &Node<'a>, properties: &mut HashSet<&'a str>) -> bool {
    match node {
        Node::Atom(_) => false,
        Node::List(head, args) => {
            let mut global = false;
            match *head {
                "NegativeDataPropertyAssertion"
                | "DataSomeValuesFrom"
                | "DataAllValuesFrom"
                | "DataHasValue" => {
                    if let Some(p) = args.first().and_then(Node::as_atom) {
                        properties.insert(p);
                    } else {
                        global = true;
                    }
                }
                "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                    if let Some(p) = args.get(1).and_then(Node::as_atom) {
                        properties.insert(p);
                    } else {
                        global = true;
                    }
                }
                "EquivalentDataProperties" | "DisjointDataProperties" => {
                    let mut found = false;
                    for p in args.iter().filter_map(Node::as_atom) {
                        properties.insert(p);
                        found = true;
                    }
                    global |= !found;
                }
                // Keys can connect data values to equality of named
                // individuals. Datatype definitions and compound data ranges
                // can affect arbitrary properties that use the defined range.
                "HasKey"
                | "DatatypeDefinition"
                | "DataOneOf"
                | "DataIntersectionOf"
                | "DataUnionOf"
                | "DataComplementOf"
                | "DatatypeRestriction" => global = true,
                _ => {}
            }
            global
                | args
                    .iter()
                    .any(|arg| unsupported_data_constraints(arg, properties))
        }
    }
}

/// `ObjectMaxCardinality(1 P)` / `ObjectExactCardinality(1 P)` — UNQUALIFIED
/// at-most-1 in superclass position. Qualified forms (a filler argument) are
/// skipped: merging their successors would need filler typing.
fn atmost1_role<'n, 'a>(node: &'n Node<'a>, kinds: [&str; 2]) -> Option<&'a str> {
    if let Node::List(h, args) = node {
        if (*h == kinds[0] || *h == kinds[1]) && args.len() == 2 {
            if args[0].as_atom() == Some("1") {
                return args[1].as_atom();
            }
        }
    }
    None
}

impl<'a> DataAbox<'a> {
    /// Return the asserted class tokens when the complete source ABox consists
    /// exclusively of atomic named-class assertions. `expected` comes from the
    /// independent streaming profile; matching it proves that no complex or
    /// malformed class assertion escaped this compact observer.
    pub fn atomic_class_assertion_classes(
        &self,
        expected: u64,
        allow_anonymous_individuals: bool,
    ) -> Option<std::collections::BTreeSet<&'a str>> {
        if expected == 0
            || self.cassert.len() as u64 != expected
            // A direct `a : owl:Nothing` is an immediate clash rather than an
            // ordinary named-class UNSAT query. Keep it on the full ABox path.
            || self.cassert.iter().any(|(class, _)| {
                matches!(
                    *class,
                    "owl:Nothing" | "<http://www.w3.org/2002/07/owl#Nothing>"
                )
            })
        {
            return None;
        }
        let classes: std::collections::BTreeSet<_> =
            self.cassert.iter().map(|(class, _)| *class).collect();
        if classes.len() <= 1 {
            return Some(classes);
        }
        // Independent class satisfiability supplies one witness per individual
        // only when that individual has a single asserted class. Otherwise the
        // conjunction can be unsatisfiable even when each class is satisfiable.
        let mut individual_classes = HashMap::default();
        for &(class, individual) in &self.cassert {
            if let Some(previous) = individual_classes.insert(individual, class) {
                if previous != class {
                    return None;
                }
            }
        }
        // With several classes, lexical individual identity must also imply
        // semantic identity. Prefixed/relative names can alias a full IRI;
        // leave such sources on the full ABox path rather than treating their
        // different spellings as independent witnesses. One class needs only
        // one shared witness, so aliases are harmless in that case.
        if classes.len() > 1
            && individual_classes.keys().any(|individual| {
                let valid_anon = allow_anonymous_individuals
                    && individual
                        .strip_prefix("_:")
                        .is_some_and(|label| !label.is_empty() && !label.contains('\\'));
                let valid_full_iri = individual
                    .strip_prefix('<')
                    .and_then(|s| s.strip_suffix('>'))
                    .is_some_and(|iri| {
                        !iri.contains('\\')
                            && iri.split_once(':').is_some_and(|(scheme, _)| {
                                scheme
                                    .as_bytes()
                                    .first()
                                    .is_some_and(u8::is_ascii_alphabetic)
                                    && scheme.bytes().all(|c| {
                                        c.is_ascii_alphanumeric() || matches!(c, b'+' | b'-' | b'.')
                                    })
                            })
                    });
                !(valid_anon || valid_full_iri)
            })
        {
            return None;
        }
        Some(classes)
    }

    pub fn observe(&mut self, node: &Node<'a>) {
        let (head, args) = match node {
            Node::List(h, a) => (*h, a),
            Node::Atom(_) => return,
        };
        match head {
            "DataPropertyRange" => {
                let args = strip_annotations(args);
                if let (Some(p), Some(Some(d))) = (
                    args.first().and_then(|n| n.as_atom()),
                    args.get(1).map(|n| n.as_atom()),
                ) {
                    self.ranges.entry(p).or_default().push(d);
                } else {
                    self.global_omission_unsafe = true;
                    if let (Some(p), Some(range @ Node::List("DataOneOf", _))) =
                        (args.first().and_then(|n| n.as_atom()), args.get(1))
                    {
                        let name = format!("__dt__c__{}", super::parse::serialize_node(range));
                        if let Some(values) = super::datatypes::bridge_exact_finite_values(&name) {
                            self.finite_ranges.entry(p).or_default().push(values);
                        }
                    } else if let (Some(p), Some(range)) =
                        (args.first().and_then(|n| n.as_atom()), args.get(1))
                    {
                        // A provably empty range (`DataComplementOf(rdfs:Literal)`,
                        // `DataIntersectionOf(xsd:integer xsd:string)`, ...) is the
                        // empty enumeration: every asserted value lies outside it.
                        if super::datatypes::extent::data_range_extent(range)
                            == Some(super::datatypes::extent::DataExtent::Empty)
                        {
                            self.finite_ranges.entry(p).or_default().push(Vec::new());
                        }
                    }
                }
            }
            "FunctionalDataProperty" => {
                let args = strip_annotations(args);
                if let Some(p) = args.first().and_then(|n| n.as_atom()) {
                    self.functional.insert(p);
                }
            }
            "DatatypeDefinition" => {
                let args = strip_annotations(args);
                if let (Some(datatype), Some(range)) = (args.first().and_then(|n| n.as_atom()), args.get(1)) {
                    if super::datatypes::extent::data_range_extent(range)
                        == Some(super::datatypes::extent::DataExtent::Empty)
                    {
                        self.empty_datatypes.insert(datatype);
                    }
                }
                // Defined datatypes still make positive-assertion omission unsafe.
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "DataPropertyDomain" => {
                let args = strip_annotations(args);
                if let (Some(p), Some(Some(c))) = (
                    args.first().and_then(|n| n.as_atom()),
                    args.get(1).map(|n| n.as_atom()),
                ) {
                    self.domains.entry(p).or_default().push(c);
                } else {
                    self.global_omission_unsafe = true;
                }
            }
            "SubDataPropertyOf" => {
                let args = strip_annotations(args);
                if let (Some(Some(s)), Some(Some(t))) = (
                    args.first().map(|n| n.as_atom()),
                    args.get(1).map(|n| n.as_atom()),
                ) {
                    self.supers.entry(s).or_default().push(t);
                } else {
                    self.global_omission_unsafe = true;
                }
            }
            "EquivalentDataProperties" => {
                let args = strip_annotations(args);
                let props: Vec<&str> = args.iter().filter_map(|n| n.as_atom()).collect();
                for k in 0..props.len().saturating_sub(1) {
                    if props[k] != props[k + 1] {
                        self.supers.entry(props[k]).or_default().push(props[k + 1]);
                        self.supers.entry(props[k + 1]).or_default().push(props[k]);
                    }
                }
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "DataPropertyAssertion" => {
                let args = strip_annotations(args);
                if self.assertions.len() >= ASSERTION_CAP {
                    self.overflow = true;
                    return;
                }
                if let (Some(p), Some(i), Some((l, suffix))) = (
                    args.first().and_then(|n| n.as_atom()),
                    args.get(1).and_then(|n| n.as_atom()),
                    parse_trailing_literal(&args, 2),
                ) {
                    self.assertions.push((p, i, l, suffix));
                } else {
                    self.global_omission_unsafe = true;
                }
            }
            "NegativeDataPropertyAssertion" => {
                let args = strip_annotations(args);
                if self.neg_assertions.len() < ASSERTION_CAP {
                    if let (Some(p), Some(i), Some((l, suffix))) = (
                        args.first().and_then(|n| n.as_atom()),
                        args.get(1).and_then(|n| n.as_atom()),
                        parse_trailing_literal(&args, 2),
                    ) {
                        self.neg_assertions.push((p, i, l, suffix));
                    }
                }
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "DisjointDataProperties" => {
                let args = strip_annotations(args);
                let props: Vec<&str> = args.iter().filter_map(|n| n.as_atom()).collect();
                if props.len() >= 2 {
                    self.disjoint_data.push(props);
                }
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "ObjectPropertyAssertion" => {
                let args = strip_annotations(args);
                if self.oedges.len() >= MERGE_EDGE_CAP {
                    self.overflow = true;
                    return;
                }
                if let (Some(role), Some(a), Some(b)) = (
                    args.first(), args.get(1).and_then(|n| n.as_atom()),
                    args.get(2).and_then(|n| n.as_atom()),
                ) {
                    match role {
                        Node::Atom(p) => self.oedges.push((p, a, b)),
                        Node::List("ObjectInverseOf", inner) => match inner.as_slice() {
                            [Node::Atom(p)] => self.oedges.push((p, b, a)),
                            _ => self.global_omission_unsafe = true,
                        },
                        _ => self.global_omission_unsafe = true,
                    }
                } else { self.global_omission_unsafe = true; }
            }
            "SymmetricObjectProperty" => {
                let args = strip_annotations(args);
                if let Some(p) = args.first().and_then(|n| n.as_atom()) {
                    self.symmetric.insert(p);
                } else {
                    self.global_omission_unsafe = true;
                }
            }
            "InverseObjectProperties" => {
                let args = strip_annotations(args);
                if let (Some(Some(p)), Some(Some(q))) = (
                    args.first().map(|n| n.as_atom()),
                    args.get(1).map(|n| n.as_atom()),
                ) {
                    self.inverses.push((p, q));
                } else {
                    self.global_omission_unsafe = true;
                }
            }
            "SubObjectPropertyOf" => {
                let args = strip_annotations(args);
                if let (Some(Some(s)), Some(Some(t))) = (
                    args.first().map(|n| n.as_atom()),
                    args.get(1).map(|n| n.as_atom()),
                ) {
                    self.osupers.entry(s).or_default().push(t);
                } else if !matches!(args.first(), Some(Node::List("ObjectPropertyChain", _))) {
                    // Record inverse-operand sub-property edges so bottom-role
                    // emptiness propagates across `ObjectInverseOf(...)`, while
                    // keeping the conservative omission fence.
                    let unwrap_role = |n: &Node<'a>| match n {
                        Node::Atom(r) => Some(*r),
                        Node::List("ObjectInverseOf", inner) => match inner.as_slice() {
                            [Node::Atom(r)] => Some(*r),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let (Some(s), Some(t)) = (
                        args.first().and_then(|n| unwrap_role(n)),
                        args.get(1).and_then(|n| unwrap_role(n)),
                    ) {
                        if is_bottom_object_property(t) {
                            self.osupers.entry(s).or_default().push(t);
                        }
                    }
                    // An inverted operand (E9) is not represented for merging.
                    self.global_omission_unsafe = true;
                }
            }
            "EquivalentObjectProperties" => {
                let args = strip_annotations(args);
                let mut all_plain = true;
                let mut roles: Vec<(&str, bool)> = Vec::new();
                for a in &args {
                    match a {
                        Node::Atom(r) => roles.push((*r, false)),
                        Node::List("ObjectInverseOf", inner) => match inner.as_slice() {
                            [Node::Atom(r)] => {
                                all_plain = false;
                                roles.push((*r, true));
                            }
                            _ => all_plain = false,
                        },
                        _ => all_plain = false,
                    }
                }
                if all_plain {
                    for k in 0..roles.len().saturating_sub(1) {
                        if roles[k].0 != roles[k + 1].0 {
                            self.osupers.entry(roles[k].0).or_default().push(roles[k + 1].0);
                            self.osupers.entry(roles[k + 1].0).or_default().push(roles[k].0);
                        }
                    }
                } else {
                    let mut plain: Vec<&str> = Vec::new();
                    let mut inv: Vec<&str> = Vec::new();
                    for &(r, is_inv) in &roles {
                        if is_inv {
                            inv.push(r);
                        } else {
                            plain.push(r);
                        }
                    }
                    for k in 0..plain.len().saturating_sub(1) {
                        if plain[k] != plain[k + 1] {
                            self.osupers.entry(plain[k]).or_default().push(plain[k + 1]);
                            self.osupers.entry(plain[k + 1]).or_default().push(plain[k]);
                        }
                    }
                    for k in 0..inv.len().saturating_sub(1) {
                        if inv[k] != inv[k + 1] {
                            self.osupers.entry(inv[k]).or_default().push(inv[k + 1]);
                            self.osupers.entry(inv[k + 1]).or_default().push(inv[k]);
                        }
                    }
                    if let (Some(&p0), Some(&q0)) = (plain.first(), inv.first()) {
                        self.inverses.push((p0, q0));
                    }
                    self.global_omission_unsafe = true;
                }
            }
            "FunctionalObjectProperty" => {
                let args = strip_annotations(args);
                if let Some(p) = args.first().and_then(|n| n.as_atom()) {
                    self.omax1.push(("", p));
                }
            }
            "ObjectPropertyDomain" => {
                let args = strip_annotations(args);
                if let (Some(Some(p)), Some(Some(c))) = (
                    args.first().map(|n| n.as_atom()),
                    args.get(1).map(|n| n.as_atom()),
                ) {
                    self.odomain.entry(p).or_default().push(c);
                }
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "ObjectPropertyRange" => {
                let args = strip_annotations(args);
                if let (Some(Some(p)), Some(Some(c))) = (
                    args.first().map(|n| n.as_atom()),
                    args.get(1).map(|n| n.as_atom()),
                ) {
                    self.orange.entry(p).or_default().push(c);
                }
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "SubClassOf" => {
                let args = strip_annotations(args);
                let (sub, sup) = match (args.first(), args.get(1)) {
                    (Some(a), Some(b)) => (a, b),
                    _ => {
                        self.global_omission_unsafe = true;
                        return;
                    }
                };
                let c = match sub.as_atom() {
                    Some(c) => c,
                    None => {
                        self.global_omission_unsafe |=
                            unsupported_data_constraints(node, &mut self.unsupported_properties);
                        return;
                    }
                };
                if let Some(d) = sup.as_atom() {
                    self.csupers.entry(c).or_default().push(d);
                } else if let Some(r) =
                    atmost1_role(sup, ["ObjectMaxCardinality", "ObjectExactCardinality"])
                {
                    self.omax1.push((c, r));
                } else if let Some(p) =
                    atmost1_role(sup, ["DataMaxCardinality", "DataExactCardinality"])
                {
                    self.dmax1.push((c, p));
                } else {
                    self.global_omission_unsafe |=
                        unsupported_data_constraints(node, &mut self.unsupported_properties);
                }
            }
            "EquivalentClasses" => {
                let args = strip_annotations(args);
                // named-named pairs feed the hierarchy; a named class equivalent
                // to an at-most-1 restriction inherits the constraint
                for k in 0..args.len() {
                    if let Some(c) = args[k].as_atom() {
                        for other in &args {
                            if let Some(d) = other.as_atom() {
                                if d != c {
                                    self.csupers.entry(c).or_default().push(d);
                                }
                            } else if let Some(r) = atmost1_role(
                                other,
                                ["ObjectMaxCardinality", "ObjectExactCardinality"],
                            ) {
                                self.omax1.push((c, r));
                            } else if let Some(p) =
                                atmost1_role(other, ["DataMaxCardinality", "DataExactCardinality"])
                            {
                                self.dmax1.push((c, p));
                            }
                        }
                    }
                }
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "ClassAssertion" => {
                let args = strip_annotations(args);
                if args.len() == 2 {
                    if let Some(i) = args[1].as_atom() {
                        match args[0] {
                            Node::Atom(c) => self.cassert.push((c, i)),
                            Node::List("DataHasValue", hv_args)
                                if self.has_value_assertions.len() < ASSERTION_CAP =>
                            {
                                let hv_args = strip_annotations(hv_args);
                                if let (Some(p), Some((l, suffix))) = (
                                    hv_args.first().and_then(|n| n.as_atom()),
                                    parse_trailing_literal(&hv_args, 1),
                                ) {
                                    self.has_value_assertions.push((p, i, l, suffix));
                                }
                            }
                            Node::List("ObjectComplementOf", comp_args)
                                if self.neg_assertions.len() < ASSERTION_CAP =>
                            {
                                if let [Node::List("DataHasValue", hv_args)] = comp_args.as_slice() {
                                    let hv_args = strip_annotations(hv_args);
                                    if let (Some(p), Some((l, suffix))) = (
                                        hv_args.first().and_then(|n| n.as_atom()),
                                        parse_trailing_literal(&hv_args, 1),
                                    ) {
                                        self.neg_assertions.push((p, i, l, suffix));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
            "DifferentIndividuals" => {
                let args = strip_annotations(args);
                let g: Vec<&str> = args.iter().filter_map(|n| n.as_atom()).collect();
                if g.len() >= 2 {
                    self.diffs.push(g);
                }
            }
            "SameIndividual" => {
                let args = strip_annotations(args);
                let g: Vec<&str> = args.iter().filter_map(|n| n.as_atom()).collect();
                for k in 1..g.len() {
                    self.sames.push((g[k - 1], g[k]));
                }
            }
            _ => {
                self.global_omission_unsafe |=
                    unsupported_data_constraints(node, &mut self.unsupported_properties);
            }
        }
    }

    /// Reflexive-transitive supers of `p` under `SubDataPropertyOf`.
    fn all_supers(&self, p: &'a str) -> Vec<&'a str> {
        let mut seen: HashSet<&str> = HashSet::default();
        let mut out = vec![p];
        seen.insert(p);
        let mut stack = vec![p];
        while let Some(x) = stack.pop() {
            if let Some(ts) = self.supers.get(x) {
                for &t in ts {
                    if seen.insert(t) {
                        out.push(t);
                        stack.push(t);
                    }
                }
            }
        }
        // Every data property is semantically below owl:topDataProperty even
        // when the source omits the tautological subproperty axiom. Include
        // every spelling observed in a constraint so top-property restrictions
        // cannot be mistaken for unrelated data.
        let known_top = self
            .ranges
            .keys()
            .chain(self.finite_ranges.keys())
            .chain(self.domains.keys())
            .copied()
            .chain(self.functional.iter().copied())
            .chain(self.supers.keys().copied())
            .chain(self.supers.values().flatten().copied())
            .chain(self.dmax1.iter().map(|(_, property)| *property))
            .chain(self.unsupported_properties.iter().copied())
            .filter(|property| is_top_data_property(property));
        for top in known_top {
            if seen.insert(top) {
                out.push(top);
            }
        }
        out
    }

    /// Reflexive-transitive supers of role `p` under simple `SubObjectPropertyOf`,
    /// `InverseObjectProperties`, and symmetry (sufficient to detect reachability
    /// of `owl:bottomObjectProperty`, because an inverse of an empty role is empty).
    fn role_supers_with_inverses(&self, p: &'a str) -> Vec<&'a str> {
        let mut seen: HashSet<&str> = HashSet::default();
        let mut out = vec![p];
        seen.insert(p);
        let mut stack = vec![p];
        while let Some(x) = stack.pop() {
            if let Some(ts) = self.osupers.get(x) {
                for &t in ts {
                    if seen.insert(t) {
                        out.push(t);
                        stack.push(t);
                    }
                }
            }
            for &(l, r) in &self.inverses {
                if l == x && seen.insert(r) {
                    out.push(r);
                    stack.push(r);
                }
                if r == x && seen.insert(l) {
                    out.push(l);
                    stack.push(l);
                }
            }
        }
        out
    }

    /// Ground ≤1-driven merge fixpoint over the named individuals. Returns the
    /// individual interner, the union-find, and the per-root named-class
    /// memberships (closed under the named hierarchy and domain/range typing),
    /// or `None` when a cap was hit (callers then skip the merge-based rules).
    ///
    /// Every step is an entailment: role assertions closed under symmetry /
    /// inverse / sub-roles, typing via declared domain/range, and merging the
    /// `R`-successors of an individual that provably satisfies `≤1 R` (OWL has
    /// no unique-name assumption, so the equality holds in every model).
    #[allow(clippy::type_complexity)]
    fn merged_roots(&self) -> Option<(HashMap<&'a str, u32>, Uf, HashMap<u32, HashSet<&'a str>>)> {
        if self.overflow {
            return None;
        }
        let mut ids: HashMap<&str, u32> = HashMap::default();
        let mut intern = |s: &'a str, ids: &mut HashMap<&'a str, u32>| -> u32 {
            let next = ids.len() as u32;
            *ids.entry(s).or_insert(next)
        };
        let mut raw_edges: Vec<(&str, u32, u32)> = Vec::new();
        for &(p, a, b) in &self.oedges {
            let ia = intern(a, &mut ids);
            let ib = intern(b, &mut ids);
            raw_edges.push((p, ia, ib));
        }
        let mut casserts: Vec<(&str, u32)> = Vec::new();
        for &(c, i) in &self.cassert {
            let ii = intern(i, &mut ids);
            casserts.push((c, ii));
        }
        let mut sames: Vec<(u32, u32)> = Vec::new();
        for &(a, b) in &self.sames {
            let ia = intern(a, &mut ids);
            let ib = intern(b, &mut ids);
            sames.push((ia, ib));
        }
        for g in &self.diffs {
            for x in g {
                intern(x, &mut ids);
            }
        }
        for &(_, i, _, _) in &self.assertions {
            intern(i, &mut ids);
        }
        if ids.len() > MERGE_IND_CAP {
            return None;
        }
        let mut uf = Uf::new(ids.len());
        for (a, b) in sames {
            uf.union(a, b);
        }
        // class ancestors memo (named hierarchy)
        let mut anc_memo: HashMap<&str, Vec<&'a str>> = HashMap::default();
        let mut ancestors =
            |c: &'a str, memo: &mut HashMap<&'a str, Vec<&'a str>>| -> Vec<&'a str> {
                if let Some(v) = memo.get(c) {
                    return v.clone();
                }
                let mut seen: HashSet<&str> = HashSet::default();
                let mut out = vec![c];
                seen.insert(c);
                let mut stack = vec![c];
                while let Some(x) = stack.pop() {
                    if let Some(ts) = self.csupers.get(x) {
                        for &t in ts {
                            if seen.insert(t) {
                                out.push(t);
                                stack.push(t);
                            }
                        }
                    }
                }
                memo.insert(c, out.clone());
                out
            };
        let mut mem: HashMap<u32, HashSet<&'a str>> = HashMap::default();
        for _ in 0..MERGE_ITER_CAP {
            // closed role-assertion set over current roots
            let mut closed: HashSet<(&str, u32, u32)> = HashSet::default();
            let mut work: Vec<(&str, u32, u32)> = Vec::new();
            for &(p, a, b) in &raw_edges {
                let e = (p, uf.find(a), uf.find(b));
                if closed.insert(e) {
                    work.push(e);
                }
            }
            while let Some((p, a, b)) = work.pop() {
                if closed.len() > MERGE_EDGE_CAP {
                    return None;
                }
                let mut push =
                    |e: (&'a str, u32, u32),
                     closed: &mut HashSet<(&'a str, u32, u32)>,
                     work: &mut Vec<(&'a str, u32, u32)>| {
                        if closed.insert(e) {
                            work.push(e);
                        }
                    };
                if let Some(ts) = self.osupers.get(p) {
                    for &t in ts {
                        push((t, a, b), &mut closed, &mut work);
                    }
                }
                if self.symmetric.contains(p) {
                    push((p, b, a), &mut closed, &mut work);
                }
                for &(x, y) in &self.inverses {
                    if x == p {
                        push((y, b, a), &mut closed, &mut work);
                    }
                    if y == p {
                        push((x, b, a), &mut closed, &mut work);
                    }
                }
            }
            // memberships: assertions + domain/range typing, closed under the
            // named hierarchy
            mem.clear();
            for &(c, i) in &casserts {
                let r = uf.find(i);
                mem.entry(r)
                    .or_default()
                    .extend(ancestors(c, &mut anc_memo));
            }
            for &(p, a, b) in &closed {
                if let Some(ds) = self.odomain.get(p) {
                    for &d in ds {
                        mem.entry(a)
                            .or_default()
                            .extend(ancestors(d, &mut anc_memo));
                    }
                }
                if let Some(rs) = self.orange.get(p) {
                    for &c in rs {
                        mem.entry(b)
                            .or_default()
                            .extend(ancestors(c, &mut anc_memo));
                    }
                }
            }
            // ≤1-driven merging
            let mut by_role: HashMap<&str, Vec<(u32, u32)>> = HashMap::default();
            for &(p, a, b) in &closed {
                by_role.entry(p).or_default().push((a, b));
            }
            let mut merged_any = false;
            for &(c, r) in &self.omax1 {
                let pairs = match by_role.get(r) {
                    Some(v) => v,
                    None => continue,
                };
                let mut first_succ: HashMap<u32, u32> = HashMap::default();
                for &(a, b) in pairs {
                    if !c.is_empty() && !mem.get(&a).is_some_and(|s| s.contains(c)) {
                        continue;
                    }
                    match first_succ.get(&a) {
                        Some(&b0) => {
                            if uf.union(b0, b) {
                                merged_any = true;
                            }
                        }
                        None => {
                            first_succ.insert(a, b);
                        }
                    }
                }
            }
            if !merged_any {
                return Some((ids, uf, mem));
            }
        }
        None
    }

    /// Whether every positive data assertion is semantically redundant with
    /// the typed object ABox used by the native nominal bridge.
    ///
    /// The accepted fragment has no data equality, keys, negative assertions,
    /// data restrictions, or property hierarchy. Every asserted literal is
    /// proved to belong to every declared range, and every named domain type is
    /// already an explicit class assertion on the same individual. Removing
    /// those concrete edges therefore preserves consistency and all object-side
    /// consequences represented by the native ABox.
    pub fn positive_assertions_redundant(&self) -> bool {
        if self.overflow
            || self.global_omission_unsafe
            || self.assertions.is_empty()
            || !self.functional.is_empty()
            || self
                .ranges
                .keys()
                .chain(self.domains.keys())
                .chain(self.supers.keys())
                .chain(self.supers.values().flatten())
                .chain(self.unsupported_properties.iter())
                .any(|p| is_bottom_data_property(p) || is_top_data_property(p))
            || self
                .domains
                .values()
                .flatten()
                .any(|c| is_nothing_class(c))
        {
            return false;
        }
        let assertions_safe =
            self.assertions
                .iter()
                .all(|&(property, individual, token, suffix)| {
                    let literal = match parse_lit(token, suffix) {
                        Some(literal) => literal,
                        None => return false,
                    };
                    let supers = self.all_supers(property);
                    if supers.iter().any(|p| {
                        is_bottom_data_property(p)
                            || is_top_data_property(p)
                            || self.unsupported_properties.contains(p)
                    }) {
                        return false;
                    }
                    let ranges_hold = supers.iter().all(|p| {
                        self.ranges.get(p).is_none_or(|ranges| {
                            ranges
                                .iter()
                                .all(|range| provably_in_datatype(&literal, range))
                        })
                    });
                    let domains_represented = supers.iter().all(|p| {
                        self.domains.get(p).is_none_or(|domains| {
                            domains
                                .iter()
                                .all(|domain| self.cassert.contains(&(*domain, individual)))
                        })
                    });
                    ranges_hold && domains_represented
                });
        if !assertions_safe {
            return false;
        }

        // An at-most-one restriction `C ⊑ ≤ 1 q` is harmless only when no
        // element of any model can carry two different asserted values of
        // `q`. Which named individuals are equal and which of them are in
        // `C` is decided by the whole ontology (inverse-functional and
        // functional roles, nominals, keys, at-most restrictions on complex
        // classes), and `merged_roots` and its named-class memberships only
        // under-approximate both: with `InverseFunctionalObjectProperty(s)`,
        // `s(a, x)`, `s(b, x)`, `⊤ ⊑ ≤ 1 u`, `u(a, "k1")` and `u(b, "k2")`
        // the closure kept `a` and `b` apart, the assertions were declared
        // redundant, and every clause worker answered the inconsistent input
        // consistent (`tests/native_data_values.rs`, `inverse_functional_merge`).
        // Accept only when every constrained property has at most one asserted
        // literal in the whole ABox, independent of equalities and
        // memberships: any number of merged owners then share that one value.
        // Equal lexical forms count once and every other pair counts as two
        // values (uncertainty fails closed); declined inputs carry their
        // assertions through the exact `DataHasValue` conversion instead.
        if self.dmax1.is_empty() {
            return true;
        }
        let mut values: HashMap<&str, (&str, Option<LitSuffix<'a>>)> = HashMap::default();
        for &(p, _, token, suffix) in &self.assertions {
            for q in self.all_supers(p) {
                if !self.dmax1.iter().any(|&(_, dp)| dp == q) {
                    continue;
                }
                match values.get(q) {
                    Some(&seen) if seen != (token, suffix) => return false,
                    Some(_) => {}
                    None => {
                        values.insert(q, (token, suffix));
                    }
                }
            }
        }
        true
    }

    /// Exact object-side projection of a bounded, string-valued functional
    /// data ABox. Different values of one functional property force different
    /// owners. Conversely, retaining all those inequalities permits extending
    /// any object model with exactly the asserted strings. Range and domain
    /// obligations must already hold; every other data interaction defers.
    /// This certificate must never be used to simply discard the assertions:
    /// the caller must install every returned inequality in the native ABox.
    pub fn functional_string_projection(&self) -> Option<Vec<(&'a str, &'a str)>> {
        if self.overflow
            || self.global_omission_unsafe
            || self.functional.is_empty()
            || self.assertions.is_empty()
            || self.assertions.len() > 256
            || !self.supers.is_empty()
            || !self.dmax1.is_empty()
            || self
                .functional
                .iter()
                .chain(self.ranges.keys())
                .chain(self.domains.keys())
                .chain(self.unsupported_properties.iter())
                .any(|p| is_top_data_property(p) || is_bottom_data_property(p))
            || self.domains.values().flatten().any(|c| is_nothing_class(c))
        {
            return None;
        }
        let mut values: HashMap<&str, Vec<(&str, String)>> = HashMap::default();
        for &(property, individual, token, suffix) in &self.assertions {
            let literal = parse_lit(token, suffix)?;
            if !is_plain_string(&literal)
                || self.unsupported_properties.contains(property)
                || is_top_data_property(property)
                || is_bottom_data_property(property)
            {
                return None;
            }
            if !self.ranges.get(property).is_none_or(|ranges| {
                ranges
                    .iter()
                    .all(|range| provably_in_datatype(&literal, range))
            }) || !self.domains.get(property).is_none_or(|domains| {
                domains
                    .iter()
                    .all(|domain| self.named_type_entailed(individual, domain))
            }) {
                return None;
            }
            if self.functional.contains(property) {
                let lexical = match literal {
                    Lit::Plain(value) | Lit::Typed(value, _) => value,
                    Lit::Lang(..) => return None,
                };
                if lexical.contains('\\') {
                    return None;
                }
                values
                    .entry(property)
                    .or_default()
                    .push((individual, unescape(lexical)));
            }
        }
        let mut different = std::collections::BTreeSet::new();
        for group in values.values() {
            for (index, (left, value)) in group.iter().enumerate() {
                for (right, other) in &group[index + 1..] {
                    if value != other {
                        if left == right {
                            return None;
                        }
                        different.insert(if left < right {
                            (*left, *right)
                        } else {
                            (*right, *left)
                        });
                    }
                }
            }
        }
        Some(different.into_iter().collect())
    }

    // Follow only asserted named-class inclusion edges. Cycles terminate and
    // complex class expressions never contribute an unproved membership.
    fn named_type_entailed(&self, individual: &str, target: &str) -> bool {
        let mut pending: Vec<&str> = self.cassert.iter()
            .filter_map(|(class, owner)| (*owner == individual).then_some(*class))
            .collect();
        let mut seen = HashSet::default();
        while let Some(class) = pending.pop() {
            if class == target {
                return true;
            }
            if seen.insert(class) {
                if let Some(supers) = self.csupers.get(class) {
                    pending.extend(supers.iter().copied());
                }
            }
        }
        false
    }

    /// `true` iff the asserted ABox provably contradicts the declared data
    /// ranges, at-most-1 constraints, `DifferentIndividuals`, or exact
    /// identical-literal assertions (`NegativeDataPropertyAssertion`,
    /// `DisjointDataProperties`). Sound for all OWL 2 and unknown/free
    /// datatypes (never assumes distinctness of different lexical forms for
    /// unknown datatypes).
    pub fn is_inconsistent(&self) -> bool {
        self.is_inconsistent_with_prefixes(&super::iri::standard_prefixes())
    }

    pub fn is_inconsistent_with_prefixes(
        &self,
        prefixes: &std::collections::BTreeMap<String, String>,
    ) -> bool {
        if self.exact_identical_literal_clash(prefixes) {
            return true;
        }
        // Any data assertion on `owl:bottomDataProperty` (directly or via
        // `SubDataPropertyOf` / `EquivalentDataProperties`), or on a property
        // whose (possibly inherited) domain is `owl:Nothing`, is inconsistent.
        for &(property, ..) in &self.assertions {
            let supers = self.all_supers(property);
            if supers.iter().any(|p| {
                is_bottom_data_property(p)
                    || self
                        .domains
                        .get(p)
                        .is_some_and(|ds| ds.iter().any(|c| is_nothing_class(c)))
            }) {
                return true;
            }
        }
        // Any object property assertion on `owl:bottomObjectProperty` (directly
        // or via `SubObjectPropertyOf` / `InverseObjectProperties`) contradicts
        // `(owl:bottomObjectProperty)^I = ∅`.
        for &(role, ..) in &self.oedges {
            if self
                .role_supers_with_inverses(role)
                .iter()
                .any(|r| is_bottom_object_property(r))
            {
                return true;
            }
        }
        // A range that is a user datatype defined as an empty range admits no
        // value, so any (possibly inherited) assertion on the property clashes.
        if !self.empty_datatypes.is_empty() {
            for &(property, ..) in &self.assertions {
                if self.all_supers(property).iter().any(|parent| {
                    self.ranges.get(parent).is_some_and(|ranges| {
                        ranges.iter().any(|range| self.empty_datatypes.contains(range))
                    })
                }) {
                    return true;
                }
            }
        }
        // A finite range is exhaustive. An asserted value outside every
        // enumerated value proves a clash; unknown equality never does.
        // Keep the existing omission fence even when these checks succeed.
        if !self.finite_ranges.is_empty() {
            for &(property, _, token, suffix) in &self.assertions {
                let value = LitSuffix::format_value(token, suffix);
                for parent in self.all_supers(property) {
                    if let Some(ranges) = self.finite_ranges.get(parent) {
                        for values in ranges {
                            if values.iter().all(|other|
                                super::datatypes::bridge_exact_value_equal(&value, other) == Some(false))
                            {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        // rule 1: literal value outside a (possibly inherited) declared range
        // (independent of merging)
        if !self.ranges.is_empty() {
            for &(p, _i, ltok, suf) in &self.assertions {
                let lit = match parse_lit(ltok, suf) {
                    Some(l) => l,
                    None => continue,
                };
                let lf = match lit_family(&lit) {
                    Some(f) => f,
                    None => continue,
                };
                for q in self.all_supers(p) {
                    if let Some(ds) = self.ranges.get(q) {
                        for d in ds {
                            if let Some(rf) = dtype_family(d) {
                                if rf != lf {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        let need_merge_rules = !self.diffs.is_empty()
            || !self.dmax1.is_empty()
            || (!self.functional.is_empty() && !self.assertions.is_empty());
        if !need_merge_rules {
            return false;
        }
        let (ids, mut uf, mem) = match self.merged_roots() {
            Some(t) => t,
            None => return false, // capped: conservative
        };
        // rule 2: two provably-distinct values on one (merged) individual for a
        // functional data property or a class-conditional `≤1 P` constraint
        let mut by_key: HashMap<(&str, u32), Vec<(&str, Option<LitSuffix<'a>>)>> = HashMap::default();
        for &(p, i, ltok, suf) in &self.assertions {
            let r = uf.find(ids[i]);
            for q in self.all_supers(p) {
                let applies = self.functional.contains(q)
                    || self
                        .dmax1
                        .iter()
                        .any(|&(c, dp)| dp == q && mem.get(&r).is_some_and(|s| s.contains(c)));
                if applies {
                    by_key.entry((q, r)).or_default().push((ltok, suf));
                }
            }
        }
        for lits in by_key.values() {
            if lits.len() < 2 {
                continue;
            }
            for (k, &(x, sx)) in lits.iter().enumerate() {
                let lx = match parse_lit(x, sx) {
                    Some(l) => l,
                    None => continue,
                };
                for &(y, sy) in &lits[k + 1..] {
                    if let Some(ly) = parse_lit(y, sy) {
                        if provably_distinct(&lx, &ly) {
                            return true;
                        }
                    }
                }
            }
        }
        // rule 3: a `DifferentIndividuals` pair forced into one equivalence class
        for g in &self.diffs {
            let mut roots: HashMap<u32, &str> = HashMap::default();
            for &x in g {
                let r = uf.find(ids[x]);
                if let Some(prev) = roots.insert(r, x) {
                    if prev != x {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Datatype-agnostic clashes depending only on identical resolved literals
    /// `(unescaped_lex, resolved_abs_dt_or_lang)`:
    /// - `DataPropertyAssertion(p, a, v)` + `NegativeDataPropertyAssertion(q, a, v)`
    ///   (or their `DataHasValue` / `ObjectComplementOf(DataHasValue)` forms)
    ///   with `p <=* q` (same individual, up to `SameIndividual` / aliases);
    /// - `DataPropertyAssertion(p, a, v)` + `DataPropertyAssertion(q, a, v)` with
    ///   `DisjointDataProperties(r1, r2)` where `r1 != r2` (OWL 2 §9.3.3 set
    ///   semantics) and `p <=* r1`, `q <=* r2`.
    fn exact_identical_literal_clash(
        &self,
        prefixes: &std::collections::BTreeMap<String, String>,
    ) -> bool {
        if (self.neg_assertions.is_empty() && self.disjoint_data.is_empty())
            || (self.assertions.is_empty() && self.has_value_assertions.is_empty())
        {
            return false;
        }
        #[derive(Clone, PartialEq, Eq, Hash)]
        enum ExactLitKey {
            Typed(String, String),
            Lang(String, String),
        }
        #[derive(Clone, PartialEq, Eq, Hash)]
        enum ExactIndKey {
            Iri(String),
            Anon(String),
        }
        let resolve = |tok: &str| -> String {
            super::iri::resolve_token_or_self(tok, prefixes).into_owned()
        };
        let ind_key = |tok: &str| -> ExactIndKey {
            if tok.starts_with("_:") {
                ExactIndKey::Anon(tok.to_string())
            } else {
                ExactIndKey::Iri(resolve(tok))
            }
        };
        let resolved_lit_key =
            |ltok: &str, suf: Option<LitSuffix<'_>>| -> Option<ExactLitKey> {
                if ltok.len() < 2 || !ltok.starts_with('"') || !ltok.ends_with('"') {
                    return None;
                }
                let lex = unescape(&ltok[1..ltok.len() - 1]);
                Some(match suf {
                    None => ExactLitKey::Typed(
                        lex,
                        "http://www.w3.org/2001/XMLSchema#string".to_string(),
                    ),
                    Some(LitSuffix::Lang(lang)) => {
                        ExactLitKey::Lang(lex, lang.to_ascii_lowercase())
                    }
                    Some(LitSuffix::Datatype(dt)) => ExactLitKey::Typed(lex, resolve(dt)),
                })
            };

        let mut sup_map: HashMap<String, Vec<String>> = HashMap::default();
        for (&sub, sups) in &self.supers {
            let entry = sup_map.entry(resolve(sub)).or_default();
            for &sup in sups {
                entry.push(resolve(sup));
            }
        }
        let all_supers_resolved = |prop_iri: &str| -> HashSet<String> {
            let mut seen: HashSet<String> = HashSet::default();
            let mut stack: Vec<String> = vec![prop_iri.to_string()];
            seen.insert(prop_iri.to_string());
            while let Some(cur) = stack.pop() {
                if let Some(nexts) = sup_map.get(&cur) {
                    for nxt in nexts {
                        if seen.insert(nxt.clone()) {
                            stack.push(nxt.clone());
                        }
                    }
                }
            }
            seen
        };

        // Resolve individual identities (including SameIndividual pairs and
        // prefix vs full-IRI aliases, keeping blank nodes distinct from IRIs).
        let mut ind_ids: HashMap<ExactIndKey, u32> = HashMap::default();
        let mut intern = |tok: &str| -> u32 {
            let key = ind_key(tok);
            let next = ind_ids.len() as u32;
            *ind_ids.entry(key).or_insert(next)
        };
        for &(_, i, ..) in self.assertions.iter().chain(&self.has_value_assertions) {
            intern(i);
        }
        for &(_, i, ..) in &self.neg_assertions {
            intern(i);
        }
        for &(a, b) in &self.sames {
            intern(a);
            intern(b);
        }
        let mut uf = Uf::new(ind_ids.len());
        for &(a, b) in &self.sames {
            let ia = ind_ids[&ind_key(a)];
            let ib = ind_ids[&ind_key(b)];
            uf.union(ia, ib);
        }

        let mut pos_by_ind_lit: HashMap<(u32, ExactLitKey), HashSet<String>> = HashMap::default();
        let mut sup_cache: HashMap<String, HashSet<String>> = HashMap::default();
        for &(p, i, ltok, suf) in self.assertions.iter().chain(&self.has_value_assertions) {
            let Some(lk) = resolved_lit_key(ltok, suf) else { continue };
            let r_ind = uf.find(ind_ids[&ind_key(i)]);
            let p_iri = resolve(p);
            let sups = sup_cache
                .entry(p_iri.clone())
                .or_insert_with(|| all_supers_resolved(&p_iri));
            pos_by_ind_lit
                .entry((r_ind, lk))
                .or_default()
                .extend(sups.iter().cloned());
        }

        // Positive vs Negative data assertion on identical resolved literal.
        for &(np, ni, nltok, nsuf) in &self.neg_assertions {
            let Some(lk) = resolved_lit_key(nltok, nsuf) else { continue };
            let r_ind = uf.find(ind_ids[&ind_key(ni)]);
            let np_iri = resolve(np);
            if pos_by_ind_lit
                .get(&(r_ind, lk))
                .is_some_and(|sups| sups.contains(&np_iri))
            {
                return true;
            }
        }

        // DisjointDataProperties on identical resolved literal.
        // OWL 2 §9.3.3 defines DisjointDataProperties over a SET of data
        // property expressions: duplicate operands collapse, so only pairs of
        // strictly distinct resolved property IRIs constrain the model.
        if !self.disjoint_data.is_empty() && !pos_by_ind_lit.is_empty() {
            // Index each resolved property to the disjoint groups containing it
            // (linear in total operands; avoids O(N^2) pairwise expansion).
            let mut prop_groups: HashMap<String, Vec<usize>> = HashMap::default();
            let mut group_count = 0usize;
            for group in &self.disjoint_data {
                let unique: HashSet<String> = group.iter().map(|&p| resolve(p)).collect();
                if unique.len() < 2 {
                    continue;
                }
                let gid = group_count;
                group_count += 1;
                for prop in unique {
                    prop_groups.entry(prop).or_default().push(gid);
                }
            }
            if group_count > 0 {
                let mut seen_group: Vec<u32> = vec![0; group_count];
                let mut epoch = 0u32;
                for sups in pos_by_ind_lit.values() {
                    epoch = epoch.wrapping_add(1);
                    if epoch == 0 {
                        seen_group.fill(0);
                        epoch = 1;
                    }
                    for prop in sups {
                        if let Some(gids) = prop_groups.get(prop) {
                            for &gid in gids {
                                if seen_group[gid] == epoch {
                                    return true;
                                }
                                seen_group[gid] = epoch;
                            }
                        }
                    }
                }
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::super::sexpr::Parser;
    use super::*;

    fn build<'a>(texts: &'a [&'a str]) -> DataAbox<'a> {
        let mut da = DataAbox::default();
        for t in texts {
            let node = Parser::new(t).parse().unwrap();
            da.observe(&node);
        }
        da
    }

    /// Issue #15: `rdf:langString` is outside the OWL 2 datatype map, so as a
    /// range or as the datatype of a typed literal it is an unknown datatype
    /// and proves no clash here. A language-tagged literal is still a value
    /// outside `xsd:string`.
    #[test]
    fn rdf_langstring_is_not_a_family_that_clashes() {
        let _test_env = crate::test_env::read();
        for range in ["rdf:langString", "<http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>"] {
            let range_axiom = format!("DataPropertyRange(<p> {range})");
            for value in [r#""x""#, r#""x"@en"#, r#""1"^^xsd:integer"#] {
                let assertion = format!("DataPropertyAssertion(<p> <a> {value})");
                assert!(!build(&[range_axiom.as_str(), assertion.as_str()]).is_inconsistent(), "{range} {value}");
            }
            let typed = format!(r#"DataPropertyAssertion(<p> <a> "x"^^{range})"#);
            assert!(!build(&["DataPropertyRange(<p> xsd:integer)", typed.as_str()]).is_inconsistent(), "{range}");
        }
        assert!(build(&["DataPropertyRange(<p> xsd:string)", r#"DataPropertyAssertion(<p> <a> "x"@en)"#]).is_inconsistent());
        assert!(build(&["DataPropertyRange(<p> xsd:integer)", r#"DataPropertyAssertion(<p> <a> "x"@en)"#]).is_inconsistent());
        assert!(!build(&["DataPropertyRange(<p> rdf:PlainLiteral)", r#"DataPropertyAssertion(<p> <a> "x"@en)"#]).is_inconsistent());
    }

    #[test]
    fn finite_range_detects_empty_string_outside_enumeration() {
        let _test_env = crate::test_env::read();
        let axioms = [
            r#"DataPropertyRange(<p> DataOneOf("driver"^^xsd:string "all"^^xsd:string))"#,
            r#"DataPropertyAssertion(<p> <a> ""^^xsd:string)"#,
        ];
        assert!(build(&axioms).is_inconsistent());
        let member = [axioms[0], r#"DataPropertyAssertion(<p> <a> "driver"^^xsd:string)"#];
        let data = build(&member);
        assert!(!data.is_inconsistent());
        assert!(data.global_omission_unsafe);
    }

    #[test]
    fn empty_complex_range_rejects_every_assertion() {
        let _test_env = crate::test_env::read();
        for range in ["DataComplementOf(rdfs:Literal)", "DataIntersectionOf(xsd:integer xsd:string)"] {
            let range_axiom = format!("DataPropertyRange(<p> {range})");
            let axioms = [range_axiom.as_str(), r#"DataPropertyAssertion(<p> <a> "1"^^xsd:integer)"#];
            assert!(build(&axioms).is_inconsistent(), "{range}");
            let inherited = [range_axiom.as_str(), "SubDataPropertyOf(<q> <p>)",
                r#"DataPropertyAssertion(<q> <a> "x")"#];
            assert!(build(&inherited).is_inconsistent(), "{range}");
            assert!(!build(&[range_axiom.as_str()]).is_inconsistent(), "{range}");
        }
        let defined = ["DatatypeDefinition(<E> DataComplementOf(rdfs:Literal))",
            "DataPropertyRange(<p> <E>)", r#"DataPropertyAssertion(<p> <a> "1"^^xsd:integer)"#];
        assert!(build(&defined).is_inconsistent());
        assert!(!build(&defined[..2]).is_inconsistent());
        // A non-empty complex range is not a clash by itself.
        let axioms = ["DataPropertyRange(<p> DataComplementOf(xsd:string))",
            r#"DataPropertyAssertion(<p> <a> "1"^^xsd:integer)"#];
        assert!(!build(&axioms).is_inconsistent());
    }

    #[test]
    fn finite_range_checks_inherited_and_multiple_ranges() {
        let _test_env = crate::test_env::read();
        let axioms = [
            "SubDataPropertyOf(<p> <q>)", "SubDataPropertyOf(<q> <r>)",
            r#"DataPropertyRange(<r> DataOneOf("red" "blue"))"#,
            r#"DataPropertyRange(<q> DataOneOf("blue" "green"))"#,
            r#"DataPropertyAssertion(<p> <a> "red")"#,
        ];
        assert!(build(&axioms).is_inconsistent());
        let top = [r#"DataPropertyRange(owl:topDataProperty DataOneOf("red"))"#,
                   r#"DataPropertyAssertion(<p> <a> "blue")"#];
        assert!(build(&top).is_inconsistent());
    }

    #[test]
    fn finite_range_uses_value_equality_and_defers_unknown_values() {
        let _test_env = crate::test_env::read();
        for (range, assertion) in [
            (r#"DataPropertyRange(<p> DataOneOf("01"^^xsd:integer))"#,
             r#"DataPropertyAssertion(<p> <a> "1"^^xsd:int)"#),
            (r#"DataPropertyRange(<p> DataOneOf("true"^^xsd:boolean))"#,
             r#"DataPropertyAssertion(<p> <a> "1"^^xsd:boolean)"#),
            (r#"DataPropertyRange(<p> DataOneOf("a"^^xsd:token))"#,
             r#"DataPropertyAssertion(<p> <a> " a "^^xsd:token)"#),
            (r#"DataPropertyRange(<p> DataOneOf("a"^^<urn:unknown> "b"))"#,
             r#"DataPropertyAssertion(<p> <a> "c")"#),
        ] {
            let axioms = [range, assertion];
            assert!(!build(&axioms).is_inconsistent(), "{range}; {assertion}");
        }
    }

    #[test]
    fn inverse_object_assertions_preserve_functional_merge_data_clash() {
        let _test_env = crate::test_env::read();
        for edges in [
            ["ObjectPropertyAssertion(ObjectInverseOf(<r>) <a> <c>)",
             "ObjectPropertyAssertion(ObjectInverseOf(<r>) <b> <c>)"],
            ["ObjectPropertyAssertion(<r> <c> <a>)",
             "ObjectPropertyAssertion(<r> <c> <b>)"],
        ] {
            let axioms = ["FunctionalObjectProperty(<r>)", "FunctionalDataProperty(<p>)",
                "DataPropertyAssertion(<p> <a> \"one\")", "DataPropertyAssertion(<p> <b> \"two\")",
                edges[0], edges[1]];
            let data = build(&axioms);
            assert!(data.is_inconsistent());
        }
        let reversed = build(&["FunctionalObjectProperty(<r>)", "FunctionalDataProperty(<p>)",
            "DataPropertyAssertion(<p> <a> \"one\")", "DataPropertyAssertion(<p> <b> \"two\")",
            "ObjectPropertyAssertion(<r> <a> <c>)", "ObjectPropertyAssertion(<r> <b> <c>)"]);
        assert!(!reversed.is_inconsistent());
    }

    #[test]
    fn functional_strings_preserve_owner_inequalities_and_equal_values() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyRange(<http://x#p> xsd:string)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"same\")",
            "DataPropertyAssertion(<http://x#p> <http://x#b> \"same\"^^xsd:string)",
            "DataPropertyAssertion(<http://x#p> <http://x#c> \"different\")",
        ]);
        assert!(!da.positive_assertions_redundant());
        assert_eq!(
            da.functional_string_projection(),
            Some(vec![
                ("<http://x#a>", "<http://x#c>"),
                ("<http://x#b>", "<http://x#c>"),
            ])
        );
    }

    #[test]
    fn functional_strings_accept_inherited_domains_without_assuming_membership() {
        let _test_env = crate::test_env::read();
        let facts = [
            "FunctionalDataProperty(<p>)",
            "DataPropertyDomain(<p> <D>)",
            "SubClassOf(<C> <B>)",
            "SubClassOf(<B> <D>)",
            "SubClassOf(<D> <B>)",
            "ClassAssertion(<C> <a>)",
            "DataPropertyAssertion(<p> <a> \"value\")",
        ];
        assert!(build(&facts).functional_string_projection().is_some());
        let mut missing = facts;
        missing[5] = "ClassAssertion(<Unrelated> <a>)";
        assert!(build(&missing).functional_string_projection().is_none());
    }

    #[test]
    fn functional_string_projection_declines_unrepresented_interactions() {
        let _test_env = crate::test_env::read();
        for extra in [
            "DataPropertyDomain(<http://x#p> <http://x#Unasserted>)",
            "SubClassOf(<http://x#C> DataHasValue(<http://x#p> \"x\"))",
            "NegativeDataPropertyAssertion(<http://x#p> <http://x#a> \"x\")",
            "SubDataPropertyOf(<http://x#p> <http://x#q>)",
            "DatatypeDefinition(<http://x#D> xsd:string)",
            "DataPropertyDomain(owl:topDataProperty <http://x#C>)",
            "DataPropertyRange(owl:topDataProperty xsd:string)",
        ] {
            let items = [
                "FunctionalDataProperty(<http://x#p>)",
                "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\")",
                extra,
            ];
            assert!(
                build(&items).functional_string_projection().is_none(),
                "{extra}"
            );
        }
    }

    #[test]
    fn langtag_literal_violates_string_range() {
        let _test_env = crate::test_env::read();
        // the ore_ont_8941 witness: range xsd:string, assertion "x"@de
        let da = build(&[
            "DataPropertyRange(<http://x#p> xsd:string)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"@de)",
        ]);
        assert!(da.is_inconsistent());
    }

    #[test]
    fn matching_string_assertion_is_fine() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "DataPropertyRange(<http://x#p> xsd:string)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"^^xsd:string)",
            "DataPropertyAssertion(<http://x#p> <http://x#b> \"plain\")",
        ]);
        assert!(!da.is_inconsistent());
    }

    #[test]
    fn positive_integer_with_redundant_named_domain_is_omittable() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "DataPropertyDomain(<http://x#year> <http://x#VintageYear>)",
            "DataPropertyRange(<http://x#year> xsd:positiveInteger)",
            "ClassAssertion(<http://x#VintageYear> <http://x#y1998>)",
            "DataPropertyAssertion(<http://x#year> <http://x#y1998> \"1998\"^^xsd:positiveInteger)",
        ]);
        assert!(da.positive_assertions_redundant());
    }

    #[test]
    fn every_well_formed_literal_is_in_rdfs_literal() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "DataPropertyRange(<http://x#p> rdfs:Literal)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"plain\")",
            "DataPropertyAssertion(<http://x#p> <http://x#b> \"1\"^^xsd:integer)",
            "DataPropertyAssertion(<http://x#p> <http://x#c> \"hallo\"@de)",
        ]);
        assert!(da.positive_assertions_redundant());
    }

    #[test]
    fn omission_certificate_rejects_missing_domain_and_data_interactions() {
        let _test_env = crate::test_env::read();
        let missing_domain = build(&[
            "DataPropertyDomain(<http://x#p> <http://x#C>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"1\"^^xsd:positiveInteger)",
        ]);
        assert!(!missing_domain.positive_assertions_redundant());

        let functional = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"1\"^^xsd:positiveInteger)",
        ]);
        assert!(!functional.positive_assertions_redundant());

        let restriction = build(&[
            "SubClassOf(<http://x#C> DataHasValue(<http://x#p> \"1\"^^xsd:integer))",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"1\"^^xsd:integer)",
        ]);
        assert!(!restriction.positive_assertions_redundant());
    }

    #[test]
    fn omission_certificate_accepts_safe_subproperty_and_at_most_one() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "SubDataPropertyOf(<http://x#p> <http://x#q>)",
            "DataPropertyRange(<http://x#q> xsd:integer)",
            "SubClassOf(<http://x#C> DataMaxCardinality(1 <http://x#p>))",
            "ClassAssertion(<http://x#C> <http://x#a>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"1\"^^xsd:integer)",
        ]);
        assert!(da.positive_assertions_redundant());
    }

    #[test]
    fn omission_certificate_rejects_two_values_under_inherited_at_most_one() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "SubDataPropertyOf(<http://x#p> <http://x#q>)",
            "SubClassOf(<http://x#C> DataExactCardinality(1 <http://x#q>))",
            "ClassAssertion(<http://x#C> <http://x#a>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"1\"^^xsd:integer)",
            "DataPropertyAssertion(<http://x#q> <http://x#a> \"2\"^^xsd:integer)",
        ]);
        assert!(!da.positive_assertions_redundant());
    }

    #[test]
    fn omission_certificate_rejects_two_values_whose_owners_may_merge() {
        let _test_env = crate::test_env::read();
        // `a = b` follows from the inverse-functional `s`, which the merge
        // closure does not model; two values of a `≤ 1` property on two
        // individuals must therefore never be declared redundant.
        let da = build(&[
            "InverseFunctionalObjectProperty(<http://x#s>)",
            "SubClassOf(owl:Thing DataMaxCardinality(1 <http://x#u>))",
            "ObjectPropertyAssertion(<http://x#s> <http://x#a> <http://x#x>)",
            "ObjectPropertyAssertion(<http://x#s> <http://x#b> <http://x#x>)",
            "DataPropertyAssertion(<http://x#u> <http://x#a> \"k1\")",
            "DataPropertyAssertion(<http://x#u> <http://x#b> \"k2\")",
        ]);
        assert!(!da.positive_assertions_redundant());
        // A class-conditional bound with a membership the named hierarchy
        // does not show (`C ≡ ∃r.⊤`) is rejected as well.
        let da = build(&[
            "EquivalentClasses(<http://x#C> ObjectSomeValuesFrom(<http://x#r> owl:Thing))",
            "SubClassOf(<http://x#C> DataMaxCardinality(1 <http://x#u>))",
            "ObjectPropertyAssertion(<http://x#r> <http://x#a> <http://x#x>)",
            "DataPropertyAssertion(<http://x#u> <http://x#a> \"1\"^^xsd:integer)",
            "DataPropertyAssertion(<http://x#u> <http://x#a> \"2\"^^xsd:integer)",
        ]);
        assert!(!da.positive_assertions_redundant());
        // One literal shared by every owner stays redundant.
        let da = build(&[
            "InverseFunctionalObjectProperty(<http://x#s>)",
            "SubClassOf(owl:Thing DataMaxCardinality(1 <http://x#u>))",
            "ObjectPropertyAssertion(<http://x#s> <http://x#a> <http://x#x>)",
            "ObjectPropertyAssertion(<http://x#s> <http://x#b> <http://x#x>)",
            "DataPropertyAssertion(<http://x#u> <http://x#a> \"k1\")",
            "DataPropertyAssertion(<http://x#u> <http://x#b> \"k1\")",
        ]);
        assert!(da.positive_assertions_redundant());
    }

    #[test]
    fn unrelated_data_restriction_does_not_poison_safe_assertions() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "SubClassOf(<http://x#C> DataSomeValuesFrom(<http://x#other> xsd:string))",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"1\"^^xsd:integer)",
        ]);
        assert!(da.positive_assertions_redundant());
    }

    #[test]
    fn omission_certificate_rejects_data_constraints_in_abox_and_subclass_lhs() {
        let _test_env = crate::test_env::read();
        let lhs = build(&[
            "SubClassOf(DataSomeValuesFrom(<http://x#p> xsd:string) <http://x#C>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\")",
        ]);
        assert!(!lhs.positive_assertions_redundant());

        let assertion = build(&[
            "ClassAssertion(DataSomeValuesFrom(<http://x#p> xsd:string) <http://x#a>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\")",
        ]);
        assert!(!assertion.positive_assertions_redundant());
    }

    #[test]
    fn top_data_property_constraint_applies_without_explicit_subproperty_axiom() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "SubClassOf(<http://x#C> DataSomeValuesFrom(owl:topDataProperty xsd:string))",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\")",
        ]);
        assert!(!da.positive_assertions_redundant());
    }

    #[test]
    fn unknown_datatype_never_clashes() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "DataPropertyRange(<http://x#p> <http://x#mytype>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"@de)",
            "DataPropertyRange(<http://x#q> rdfs:Literal)",
            "DataPropertyAssertion(<http://x#q> <http://x#a> \"5\"^^xsd:int)",
        ]);
        assert!(!da.is_inconsistent());
    }

    #[test]
    fn string_literal_violates_int_range() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "DataPropertyRange(<http://x#p> xsd:int)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"abc\"^^xsd:string)",
        ]);
        assert!(da.is_inconsistent());
    }

    #[test]
    fn range_inherited_through_subproperty() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "SubDataPropertyOf(<http://x#p> <http://x#q>)",
            "DataPropertyRange(<http://x#q> xsd:string)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"@en)",
        ]);
        assert!(da.is_inconsistent());
    }

    #[test]
    fn functional_distinct_strings_clash() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\")",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"y\"^^xsd:string)",
        ]);
        assert!(da.is_inconsistent());
    }

    #[test]
    fn functional_same_value_no_clash() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"5\"^^xsd:int)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"05\"^^xsd:integer)",
            "DataPropertyAssertion(<http://x#p> <http://x#b> \"7\"^^xsd:int)",
        ]);
        assert!(!da.is_inconsistent());
    }

    #[test]
    fn functional_distinct_integers_clash() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"5\"^^xsd:int)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"6\"^^xsd:int)",
        ]);
        assert!(da.is_inconsistent());
    }

    #[test]
    fn functional_token_vs_string_lexical_not_compared() {
        let _test_env = crate::test_env::read();
        // xsd:token whitespace-collapses; "a b" token could equal "a  b"
        // string-wise post-normalisation, so no lexical comparison is made.
        let da = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"a  b\"^^xsd:token)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"a b\")",
        ]);
        assert!(!da.is_inconsistent());
    }

    #[test]
    fn merge_via_symmetric_domain_exact1_then_data_max1_clash() {
        let _test_env = crate::test_env::read();
        // the ore_ont_13912 witness: Owner is symmetric with domain Photo, so
        // the shared owner is a Photo with two Owner-successors; Photo ⊑ =1
        // Owner merges them; the merged photo has two distinct url strings
        // against Photo ⊑ ≤1 url.
        let da = build(&[
            "SubClassOf(<http://f#Photo> ObjectExactCardinality(1 <http://f#Owner>))",
            "SubClassOf(<http://f#Photo> DataMaxCardinality(1 <http://f#url>))",
            "SymmetricObjectProperty(<http://f#Owner>)",
            "ObjectPropertyDomain(<http://f#Owner> <http://f#Photo>)",
            "ObjectPropertyAssertion(<http://f#Owner> <http://f#p1> <http://f#u>)",
            "DataPropertyAssertion(<http://f#url> <http://f#p1> \"a\")",
            "ObjectPropertyAssertion(<http://f#Owner> <http://f#p2> <http://f#u>)",
            "DataPropertyAssertion(<http://f#url> <http://f#p2> \"b\")",
        ]);
        assert!(da.is_inconsistent());
    }

    #[test]
    fn no_merge_with_distinct_owners() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "SubClassOf(<http://f#Photo> ObjectExactCardinality(1 <http://f#Owner>))",
            "SubClassOf(<http://f#Photo> DataMaxCardinality(1 <http://f#url>))",
            "SymmetricObjectProperty(<http://f#Owner>)",
            "ObjectPropertyDomain(<http://f#Owner> <http://f#Photo>)",
            "ObjectPropertyAssertion(<http://f#Owner> <http://f#p1> <http://f#u1>)",
            "DataPropertyAssertion(<http://f#url> <http://f#p1> \"a\")",
            "ObjectPropertyAssertion(<http://f#Owner> <http://f#p2> <http://f#u2>)",
            "DataPropertyAssertion(<http://f#url> <http://f#p2> \"b\")",
        ]);
        assert!(!da.is_inconsistent());
    }

    #[test]
    fn functional_role_merge_clashes_with_different_individuals() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "FunctionalObjectProperty(<http://f#r>)",
            "ObjectPropertyAssertion(<http://f#r> <http://f#a> <http://f#b>)",
            "ObjectPropertyAssertion(<http://f#r> <http://f#a> <http://f#c>)",
            "DifferentIndividuals(<http://f#b> <http://f#c>)",
        ]);
        assert!(da.is_inconsistent());
        let ok = build(&[
            "FunctionalObjectProperty(<http://f#r>)",
            "ObjectPropertyAssertion(<http://f#r> <http://f#a> <http://f#b>)",
            "ObjectPropertyAssertion(<http://f#r> <http://f#a> <http://f#c>)",
        ]);
        assert!(!ok.is_inconsistent());
    }

    #[test]
    fn same_individual_violates_different_individuals() {
        let _test_env = crate::test_env::read();
        let da = build(&[
            "SameIndividual(<http://f#a> <http://f#b>)",
            "DifferentIndividuals(<http://f#a> <http://f#b>)",
        ]);
        assert!(da.is_inconsistent());
    }

    #[test]
    fn functional_lang_pairs() {
        let _test_env = crate::test_env::read();
        let same = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"@en)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"@EN)",
        ]);
        assert!(!same.is_inconsistent());
        let diff = build(&[
            "FunctionalDataProperty(<http://x#p>)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"@en)",
            "DataPropertyAssertion(<http://x#p> <http://x#a> \"x\"@de)",
        ]);
        assert!(diff.is_inconsistent());
    }

    #[test]
    fn finite_range_clashes_with_language_tagged_literal() {
        let _test_env = crate::test_env::read();
        let src = "\
Prefix(:=<http://ex.org/d05#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/d05>
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:dp DataOneOf(\"hello\"^^xsd:string))
  DataPropertyAssertion(:dp :a \"hello\"@en)
)";
        let fr = crate::frontend::ofn_to_clauses(src).unwrap();
        assert!(fr.abox_inconsistent, "language-tagged literal must clash with xsd:string DataOneOf");
    }

    #[test]
    fn exact_identical_literal_clashes_for_free_datatypes() {
        let _test_env = crate::test_env::read();
        let mut prefixes = super::super::iri::standard_prefixes();
        prefixes.insert(String::new(), "http://example.org/u#".to_string());

        // Mixed prefix vs full-IRI spelling of the same unknown datatype literal
        let pos_neg = build(&[
            "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date)",
            "NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^<http://www.w3.org/2001/XMLSchema#date>)",
        ]);
        assert!(pos_neg.is_inconsistent_with_prefixes(&prefixes));

        // DisjointDataProperties on identical unknown-datatype literal
        let disj = build(&[
            "DisjointDataProperties(:p :q)",
            "DataPropertyAssertion(:p :a \"v\"^^:myDt)",
            "DataPropertyAssertion(:q :a \"v\"^^<http://example.org/u#myDt>)",
        ]);
        assert!(disj.is_inconsistent_with_prefixes(&prefixes));

        // DisjointDataProperties set semantics (OWL 2 §9.3.3): duplicate
        // operands (same token or mixed prefix/full-IRI spelling) collapse and
        // must NEVER cause a self-disjointness clash.
        for dup in [
            "DisjointDataProperties(:p :p)",
            "DisjointDataProperties(:p :q :p)",
            "DisjointDataProperties(:p <http://example.org/u#p>)",
            "DisjointDataProperties(:p :q <http://example.org/u#p>)",
        ] {
            let axioms = [
                dup,
                "DataPropertyAssertion(:p :a \"v\"^^:myDt)",
            ];
            let consistent = build(&axioms);
            assert!(
                !consistent.is_inconsistent_with_prefixes(&prefixes),
                "duplicate DisjointDataProperties operand must stay consistent: {dup}"
            );
        }

        // Distinct disjoint properties with SubDataPropertyOf or EquivalentDataProperties
        // DO genuinely clash.
        let disj_sub = build(&[
            "DisjointDataProperties(:p :q)",
            "SubDataPropertyOf(:r :p)",
            "SubDataPropertyOf(:r :q)",
            "DataPropertyAssertion(:r :a \"v\"^^:myDt)",
        ]);
        assert!(disj_sub.is_inconsistent_with_prefixes(&prefixes));

        let disj_eq = build(&[
            "DisjointDataProperties(:p :q)",
            "EquivalentDataProperties(:p <http://example.org/u#q>)",
            "DataPropertyAssertion(:p :a \"v\"^^:myDt)",
        ]);
        assert!(disj_eq.is_inconsistent_with_prefixes(&prefixes));

        // SameIndividual merges across mixed prefix/full-IRI spellings.
        let disj_same = build(&[
            "DisjointDataProperties(:p :q)",
            "SameIndividual(:a <http://example.org/u#b>)",
            "DataPropertyAssertion(:p :a \"v\"^^:myDt)",
            "DataPropertyAssertion(:q :b \"v\"^^<http://example.org/u#myDt>)",
        ]);
        assert!(disj_same.is_inconsistent_with_prefixes(&prefixes));

        // Blank node _:b1 stays distinct from an IRI token.
        let anon_vs_iri = build(&[
            "DataPropertyAssertion(:p _:b1 \"v\"^^:myDt)",
            "NegativeDataPropertyAssertion(:p <_:b1> \"v\"^^:myDt)",
        ]);
        assert!(!anon_vs_iri.is_inconsistent_with_prefixes(&prefixes));

        // DataPropertyAssertion vs ClassAssertion(ObjectComplementOf(DataHasValue))
        let hv_neg = build(&[
            "DataPropertyAssertion(:p :a \"v1\"^^:myDt)",
            "ClassAssertion(ObjectComplementOf(DataHasValue(:p \"v1\"^^<http://example.org/u#myDt>)) :a)",
        ]);
        assert!(hv_neg.is_inconsistent_with_prefixes(&prefixes));

        // Two different lexical forms of an unknown datatype under FunctionalDataProperty
        // must NEVER be assumed distinct.
        let diff_lex = build(&[
            "FunctionalDataProperty(:p)",
            "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date)",
            "DataPropertyAssertion(:p :a \"2020-01-02\"^^xsd:date)",
        ]);
        assert!(!diff_lex.is_inconsistent_with_prefixes(&prefixes));

        // Language tags are case-insensitive (BCP 47 / OWL 2 §4.3): `@en` and `@EN`
        // must match directly inside `exact_identical_literal_clash`.
        let lang_neg = build(&[
            "DataPropertyAssertion(:p :a \"hi\"@en)",
            "NegativeDataPropertyAssertion(:p :a \"hi\"@EN)",
        ]);
        assert!(lang_neg.exact_identical_literal_clash(&prefixes));
        let lang_disj = build(&[
            "DisjointDataProperties(:p :q)",
            "DataPropertyAssertion(:p :a \"hi\"@en-US)",
            "DataPropertyAssertion(:q :a \"hi\"@EN-us)",
        ]);
        assert!(lang_disj.exact_identical_literal_clash(&prefixes));

        // `parse_trailing_literal` must reject trailing garbage (>3 tokens or 3
        // tokens without `^^`), never silently truncating to a plain literal.
        for bad in [
            "DataPropertyAssertion(:p :a \"x\" :bad :extra)",
            "DataPropertyAssertion(:p :a \"x\" ^^ xsd:string :extra)",
        ] {
            let node = Parser::new(bad).parse().unwrap();
            let Node::List(_, raw) = &node else { panic!("expected list") };
            let args: Vec<&Node<'_>> = raw.iter().collect();
            assert!(
                parse_trailing_literal(&args, 2).is_none(),
                "trailing malformed tokens must be rejected: {bad}"
            );
        }
    }
}
