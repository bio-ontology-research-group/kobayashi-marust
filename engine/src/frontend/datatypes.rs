//! Datatype (concrete-domain) reasoning for the `__dt__` abstraction.
//!
//! The frontend abstracts data expressions to concepts: `__dt__<name>` for a
//! named datatype, `__dt__val__<literal>` for a literal value
//! (`DataHasValue`), and `__dt__c__<canonical text>` for a complex range
//! (facet restriction, `DataOneOf`, boolean combinations).  Those concepts
//! carry no semantics by themselves — this module decides the OWL 2 datatype
//! map relations between the ones that actually occur in the clause set and
//! emits ordinary DL clauses for them:
//!
//!   * membership      `v ∈ D`        ⇝  `__dt__val__v(x) → __dt__D(x)`
//!   * non-membership  `v ∉ D`        ⇝  `__dt__val__v(x) ∧ __dt__D(x) → ⊥`
//!   * value equality  `v = w`        ⇝  inclusions both ways
//!   * value clash     `v ≠ w`        ⇝  `__dt__val__v(x) ∧ __dt__val__w(x) → ⊥`
//!     (a data node denotes one value, so distinct values are disjoint)
//!   * range subsumption / disjointness between named/complex ranges
//!   * finite covers   `|D| ≤ cap`    ⇝  `__dt__D(x) → ⋁ __dt__val__vᵢ(x)`
//!     (with the value clashes this gives finite-range counting through the
//!     engine's standard equality reasoning, e.g. `≥3 p.xsd:boolean ⊑ ⊥`)
//!
//! Every decision procedure returns `Option<bool>`; `None` (unknown) emits
//! nothing, so unsupported corners (patterns, dateTime arithmetic, …) degrade
//! to the old sound-but-incomplete abstraction, never to a wrong clause.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use super::clauses::{clause, Atom, DLClause, Term};
use super::sexpr::{Node, Parser};

/// Exact rational value (normalised, den > 0).  Numerics in the OWL 2 map
/// (`owl:real` and below, plus finite float/double values) are rationals.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Rat {
    num: i128,
    den: i128,
}

impl Rat {
    fn new(num: i128, den: i128) -> Option<Rat> {
        if den == 0 {
            return None;
        }
        let (mut n, mut d) = if den < 0 {
            (num.checked_neg()?, den.checked_neg()?)
        } else {
            (num, den)
        };
        let g = gcd(n.unsigned_abs(), d.unsigned_abs()) as i128;
        if g > 1 {
            n /= g;
            d /= g;
        }
        Some(Rat { num: n, den: d })
    }
    fn from_int(n: i128) -> Rat {
        Rat { num: n, den: 1 }
    }
    fn is_integer(&self) -> bool {
        self.den == 1
    }
    /// `true` iff this reduced fraction has a terminating decimal expansion
    /// (`den = 2^a * 5^b`, the value space of `xsd:decimal`).
    fn is_decimal(&self) -> bool {
        let mut d = self.den;
        while d % 2 == 0 {
            d /= 2;
        }
        while d % 5 == 0 {
            d /= 5;
        }
        d == 1
    }
    /// Exact total comparison of two reduced rationals (`den > 0`), using
    /// 256-bit cross-multiplication so `i128` overflow is impossible.
    fn cmp_exact(&self, other: &Rat) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (self.num.cmp(&0), other.num.cmp(&0)) {
            (Ordering::Less, Ordering::Equal | Ordering::Greater) => Ordering::Less,
            (Ordering::Equal | Ordering::Greater, Ordering::Less) => Ordering::Greater,
            (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
            (Ordering::Equal, Ordering::Greater) => Ordering::Less,
            (Ordering::Greater, Ordering::Equal) => Ordering::Greater,
            (Ordering::Greater, Ordering::Greater) => {
                let lhs = mul_u128_wide(self.num as u128, other.den as u128);
                let rhs = mul_u128_wide(other.num as u128, self.den as u128);
                lhs.cmp(&rhs)
            }
            (Ordering::Less, Ordering::Less) => {
                let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den as u128);
                let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den as u128);
                rhs.cmp(&lhs)
            }
        }
    }
    /// `self < other` (exact 256-bit cross-multiplication).
    fn lt(&self, other: &Rat) -> Option<bool> {
        Some(self.cmp_exact(other).is_lt())
    }
    fn le(&self, other: &Rat) -> Option<bool> {
        Some(self.cmp_exact(other).is_le())
    }
}

/// Exact unsigned 128×128 → 256-bit product `(hi, lo)`.
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    const MASK: u128 = (1u128 << 64) - 1;
    let a_lo = a & MASK;
    let a_hi = a >> 64;
    let b_lo = b & MASK;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 & MASK) + (p2 & MASK);
    let lo = (p0 & MASK) | ((mid & MASK) << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

pub(super) fn swrl_math_has_non_numeric_argument(iri: &str, literals: &[&str]) -> bool {
    let iri = iri.strip_prefix('<').and_then(|s| s.strip_suffix('>')).unwrap_or(iri);
    matches!(iri.strip_prefix("http://www.w3.org/2003/11/swrlb#"), Some("add" | "subtract"))
        && literals.iter().any(|literal| matches!(parse_literal(literal),
            Some((Val::Bool(_) | Val::Str(..) | Val::DateTime(_), _))))
}

/// Evaluate a fully bound SWRL numeric relation using datatype-specific arithmetic.
/// `None` is an unsupported or unrepresentable obligation, never a false body.
/// This helper does not license dropping a rule or assuming its data properties
/// are closed: the rule backend must still consider all model bindings.
pub fn swrl_numeric_relation(iri: &str, literals: &[&str]) -> Option<bool> {
    let iri = if iri.starts_with('<') { iri.strip_prefix('<')?.strip_suffix('>')? } else { iri };
    let operator = iri.strip_prefix("http://www.w3.org/2003/11/swrlb#")?;
    fn numeric(token: &str) -> Option<Rat> {
        let close = token.rfind('"')?;
        if !token.starts_with('"') || close == 0 { return None; }
        let datatype = builtin_datatype_key(token[close + 1..].strip_prefix("^^")?)?;
        let domain = named_dt_kind(datatype)?;
        // IEEE values need their own arithmetic/promotion implementation.
        // Decimal and integer-derived literals share exact rational values,
        // but each integer datatype's lexical and value bounds must be checked.
        if datatype != "decimal" && !domain.integral { return None; }
        let lex = token[1..close].trim();
        if lex.contains(['e', 'E']) || (domain.integral && lex.contains('.')) {
            return None;
        }
        let digits = lex.strip_prefix(['+', '-']).unwrap_or(lex);
        if !digits.chars().any(|c| c.is_ascii_digit())
            || digits.chars().any(|c| !c.is_ascii_digit() && c != '.') {
            return None;
        }
        let value = parse_decimal(lex)?;
        if domain.min.is_some_and(|bound| value.num < bound)
            || domain.max.is_some_and(|bound| value.num > bound) {
            return None;
        }
        Some(value)
    }
    if swrl_math_has_non_numeric_argument(iri, literals) {
        return Some(false);
    }
    if literals.iter().any(|literal| exact_ieee_literal(literal)) {
        return swrl_ieee_relation(operator, literals);
    }
    let values: Vec<Rat> = literals.iter().map(|value| numeric(value)).collect::<Option<_>>()?;
    fn sum(left: Rat, right: Rat, subtract: bool) -> Option<Rat> {
        let left_num = left.num.checked_mul(right.den)?;
        let right_num = right.num.checked_mul(left.den)?;
        let numerator = if subtract { left_num.checked_sub(right_num)? }
            else { left_num.checked_add(right_num)? };
        Rat::new(numerator, left.den.checked_mul(right.den)?)
    }
    match (operator, values.as_slice()) {
        ("equal", [a, b]) => Some(a == b),
        ("notEqual", [a, b]) => Some(a != b),
        ("lessThan", [a, b]) => a.lt(b),
        ("lessThanOrEqual", [a, b]) => a.le(b),
        ("greaterThan", [a, b]) => b.lt(a),
        ("greaterThanOrEqual", [a, b]) => b.le(a),
        ("subtract", [result, a, b]) => Some(*result == sum(*a, *b, true)?),
        ("add", [result, a, rest @ ..]) if !rest.is_empty() => {
            let mut value = *a;
            for operand in rest { value = sum(value, *operand, false)?; }
            Some(*result == value)
        }
        _ => None,
    }
}

// IEEE operators preserve the selected width. OWL literal identity remains
// separate from numeric comparison (notably signed zero and NaN).
fn swrl_ieee_relation(operator: &str, literals: &[&str]) -> Option<bool> {
    let values: Vec<_> = literals.iter().map(|literal| parse_literal(literal).map(|v| v.0)).collect::<Option<_>>()?;
    let wide = values.iter().any(|value| matches!(value, Val::Float64(_)));
    if matches!(operator, "add" | "subtract") && wide
        && values.iter().any(|value| matches!(value, Val::Float32(_))) {
        // Arithmetic promotion depends on operands, not the result slot.
        // Mixed-width arithmetic is deferred until that distinction is modeled.
        return None;
    }
    macro_rules! evaluate {
        ($ty:ty, $variant:ident) => {{
            let mut numbers: Vec<$ty> = Vec::new();
            for (value, literal) in values.iter().zip(literals) {
                let number = match value {
                    Val::$variant(bits) => <$ty>::from_bits(*bits),
                    Val::Float32(bits) if wide => f32::from_bits(*bits) as $ty,
                    // Zero promotes exactly at either IEEE width. Other decimal
                    // promotions await a correctly rounded conversion backend.
                    Val::Num(value) if value.num == 0 &&
                        swrl_numeric_relation("http://www.w3.org/2003/11/swrlb#equal", &[literal, literal]) == Some(true) => 0.0,
                    _ => return None,
                };
                numbers.push(number);
            }
            match (operator, numbers.as_slice()) {
                ("equal", [a, b]) => Some(a == b),
                ("notEqual", [a, b]) => Some(a != b),
                ("lessThan", [a, b]) => Some(a < b),
                ("lessThanOrEqual", [a, b]) => Some(a <= b),
                ("greaterThan", [a, b]) => Some(a > b),
                ("greaterThanOrEqual", [a, b]) => Some(a >= b),
                ("subtract", [result, a, b]) => Some(*result == *a - *b),
                ("add", [result, a, rest @ ..]) if !rest.is_empty() => {
                    Some(*result == rest.iter().fold(*a, |sum, value| sum + *value))
                }
                _ => None,
            }
        }};
    }
    if wide { evaluate!(f64, Float64) } else { evaluate!(f32, Float32) }
}

/// Bind known numeric operands, preserving IEEE width or exact decimal value.
/// This does not assert completeness of any data-property extension.
pub fn swrl_numeric_output(iri: &str, operands: &[&str]) -> Option<String> {
    let operator = iri.trim_start_matches('<').trim_end_matches('>')
        .strip_prefix("http://www.w3.org/2003/11/swrlb#")?;
    if !matches!((operator, operands.len()), ("add", 2..) | ("subtract", 2)) {
        return None;
    }
    if operands.iter().any(|operand| exact_ieee_literal(operand)) {
        let values: Vec<_> = operands.iter().map(|operand| parse_literal(operand).map(|v| v.0)).collect::<Option<_>>()?;
        macro_rules! output {
            ($ty:ty, $variant:ident, $datatype:literal) => {{
                let numbers: Vec<$ty> = values.iter().map(|value| match value {
                    Val::$variant(bits) => Some(<$ty>::from_bits(*bits)),
                    _ => None,
                }).collect::<Option<_>>()?;
                let value = numbers[1..].iter().fold(numbers[0], |value, operand|
                    if operator == "subtract" { value - *operand } else { value + *operand });
                let lexical = if value.is_nan() { "NaN".to_string() }
                    else if value == <$ty>::INFINITY { "INF".to_string() }
                    else if value == <$ty>::NEG_INFINITY { "-INF".to_string() }
                    else { value.to_string() };
                let result = format!("\"{lexical}\"^^<http://www.w3.org/2001/XMLSchema#{}>", $datatype);
                let mut args = vec![result.as_str()];
                args.extend_from_slice(operands);
                return (swrl_numeric_relation(iri, &args) == Some(true)).then_some(result);
            }};
        }
        if matches!(values[0], Val::Float32(_)) { output!(f32, Float32, "float"); }
        else { output!(f64, Float64, "double"); }
    }
    let mut values = Vec::with_capacity(operands.len());
    for operand in operands {
        // Reuse the strict lexical, datatype and derived-bound checks.
        if swrl_numeric_relation("http://www.w3.org/2003/11/swrlb#equal",
            &[operand, operand]) != Some(true) { return None }
        let (Val::Num(value), _) = parse_literal(operand)? else { return None };
        values.push(value);
    }
    let mut result = values[0];
    for value in &values[1..] {
        let left = result.num.checked_mul(value.den)?;
        let right = value.num.checked_mul(result.den)?;
        let numerator = if operator == "subtract" { left.checked_sub(right)? }
            else { left.checked_add(right)? };
        result = Rat::new(numerator, result.den.checked_mul(value.den)?)?;
    }
    let magnitude = result.num.unsigned_abs();
    let denominator = result.den as u128;
    let mut lexical = format!("{}{}", if result.num < 0 { "-" } else { "" },
        magnitude / denominator);
    let mut remainder = magnitude % denominator;
    if remainder != 0 {
        lexical.push('.');
        while remainder != 0 {
            remainder = remainder.checked_mul(10)?;
            lexical.push(char::from(b'0' + (remainder / denominator) as u8));
            remainder %= denominator;
        }
    }
    let output = format!("\"{lexical}\"^^<http://www.w3.org/2001/XMLSchema#decimal>");
    let mut args = vec![output.as_str()];
    args.extend_from_slice(operands);
    (swrl_numeric_relation(iri, &args) == Some(true)).then_some(output)
}

#[cfg(test)]
mod swrl_numeric_tests {
    use super::swrl_numeric_relation;
    fn relation(operator: &str, args: &[&str]) -> Option<bool> {
        swrl_numeric_relation(&format!("<http://www.w3.org/2003/11/swrlb#{operator}>"), args)
    }
    #[test]
    fn arithmetic_output_binds_exact_values_and_defers_invalid_operands() {
        let _test_env = crate::test_env::read();
        let output = |op: &str, args: &[&str]| super::swrl_numeric_output(
            &format!("http://www.w3.org/2003/11/swrlb#{op}"), args);
        let a = "\"0.1\"^^xsd:decimal";
        let b = "\"0.2\"^^xsd:decimal";
        let value = output("add", &[a, b]).unwrap();
        assert_eq!(relation("equal", &[&value, "\"0.3\"^^xsd:decimal"]), Some(true));
        let value = output("subtract", &[a, b]).unwrap();
        assert_eq!(relation("equal", &[&value, "\"-0.1\"^^xsd:decimal"]), Some(true));
        let value = output("add", &["\"9007199254740993\"^^xsd:integer", "\"1\"^^xsd:integer"]).unwrap();
        assert_eq!(relation("equal", &[&value, "\"9007199254740994\"^^xsd:integer"]), Some(true));
        assert!(output("add", &["\"256\"^^xsd:unsignedByte", a]).is_none());
        assert!(output("add", &["\"0.1\"^^xsd:double", b]).is_none());
        assert!(output("add", &[a]).is_none());
        assert!(output("subtract", &[a, b, a]).is_none());
    }
    #[test]
    fn ieee_graph_subtraction_preserves_width_and_numeric_comparison() {
        let _test_env = crate::test_env::read();
        let a = "\"102.92\"^^xsd:float";
        let b = "\"100.89\"^^xsd:float";
        let result = super::swrl_numeric_output("http://www.w3.org/2003/11/swrlb#subtract", &[a, b]).unwrap();
        assert!(result.ends_with("#float>"));
        assert_eq!(relation("subtract", &[&result, a, b]), Some(true));
        assert_eq!(relation("greaterThan", &[&result, "\"0\"^^xsd:int"]), Some(true));
        assert_eq!(relation("equal", &["\"-0\"^^xsd:float", "\"0\"^^xsd:float"]), Some(true));
        assert_eq!(relation("greaterThan", &["\"NaN\"^^xsd:float", "\"0\"^^xsd:int"]), Some(false));
        assert_eq!(relation("equal", &["\"16777217\"^^xsd:float", "\"16777216\"^^xsd:double"]), Some(true));
        assert_eq!(relation("equal", &[a, "\"102.92\"^^xsd:decimal"]), None);
        assert_eq!(relation("add", &["\"16777216\"^^xsd:float", "\"16777216\"^^xsd:float", "\"1\"^^xsd:float"]), Some(true));
        assert_eq!(relation("add", &["\"16777217\"^^xsd:double", "\"16777216\"^^xsd:double", "\"1\"^^xsd:double"]), Some(true));
        assert_eq!(relation("subtract", &["\"2.03\"^^xsd:double", a, b]), None);
        assert_eq!(relation("greaterThan", &["\"INF\"^^xsd:float", "\"0\"^^xsd:int"]), Some(true));
        assert!(super::swrl_numeric_output("http://www.w3.org/2003/11/swrlb#subtract", &["\"INF\"^^xsd:float", "\"INF\"^^xsd:float"]).is_none());
    }

    #[test]
    fn decimal_arithmetic_and_result_position_are_exact() {
        let _test_env = crate::test_env::read();
        assert_eq!(relation("add", &["\"0.3\"^^xsd:decimal", "\"0.1\"^^xsd:decimal", "\"0.2\"^^xsd:decimal"]), Some(true));
        assert_eq!(relation("subtract", &["\"-2\"^^xsd:integer", "\"1\"^^xsd:integer", "\"3\"^^xsd:integer"]), Some(true));
        assert_eq!(relation("subtract", &["\"2\"^^xsd:integer", "\"1\"^^xsd:integer", "\"3\"^^xsd:integer"]), Some(false));
        assert_eq!(relation("greaterThan", &["\"9007199254740993\"^^xsd:integer", "\"9007199254740992\"^^xsd:integer"]), Some(true));
        assert_eq!(relation("equal", &["\"1\"^^xsd:integer", "\"1.00\"^^xsd:decimal"]), Some(true));
    }
    #[test]
    fn unsupported_or_invalid_values_are_obligations_not_false() {
        let _test_env = crate::test_env::read();
        assert_eq!(relation("add", &["\"1\"^^xsd:integer"]), None);
        assert_eq!(relation("equal", &["\"1.1\"^^xsd:integer", "\"1.1\"^^xsd:decimal"]), None);
        assert_eq!(relation("equal", &["\"--1\"^^xsd:integer", "\"-1\"^^xsd:integer"]), None);
        assert_eq!(relation("equal", &["\"1E2\"^^xsd:decimal", "\"100\"^^xsd:integer"]), None);
        assert_eq!(relation("equal", &["\"NaN\"^^xsd:double", "\"NaN\"^^xsd:double"]), Some(false));
        assert_eq!(swrl_numeric_relation("http://example.org/swrlb#equal", &["\"1\"^^xsd:integer", "\"1\"^^xsd:integer"]), None);
    }
    #[test]
    fn integer_derived_literals_validate_their_value_bounds() {
        let _test_env = crate::test_env::read();
        assert_eq!(relation("greaterThan", &["\"18\"^^xsd:int", "\"17\"^^xsd:long"]), Some(true));
        assert_eq!(relation("equal", &["\"255\"^^xsd:unsignedByte", "\"255\"^^xsd:integer"]), Some(true));
        assert_eq!(relation("equal", &["\"256\"^^xsd:unsignedByte", "\"256\"^^xsd:integer"]), None);
        assert_eq!(relation("equal", &["\"0\"^^xsd:positiveInteger", "\"0\"^^xsd:integer"]), None);
        assert_eq!(relation("equal", &["\"1.0\"^^xsd:int", "\"1\"^^xsd:integer"]), None);
    }
}

/// A parsed literal value in the OWL 2 datatype map.
#[derive(Clone, PartialEq, Debug)]
enum Val {
    Num(Rat),
    Float32(u32),
    Float64(u64),
    DateTime(super::datetime_value::DateTimeValue),
    Bool(bool),
    /// string with optional language tag
    Str(String, Option<String>),
    /// `xsd:anyURI` value: the IRI denoted by the literal under the identity
    /// lexical mapping of XSD 1.1 section 3.3.17.2 (OWL 2 parses relative IRIs
    /// as-is without whitespace collapsing).
    Uri(String),
    /// `rdf:XMLLiteral` value: the lexical form, which RDF requires to be in
    /// exclusive canonical XML, so lexical identity is value identity.
    Xml(String),
    /// `xsd:hexBinary` value: decoded octet sequence (disjoint from base64Binary).
    HexBinary(Vec<u8>),
    /// `xsd:base64Binary` value: decoded octet sequence (disjoint from hexBinary).
    Base64Binary(Vec<u8>),
    /// recognised datatype but value not represented exactly (e.g. enormous
    /// exponents) — comparable only for identity of the raw token
    Opaque(String),
}

/// Top-level value-space partition of the OWL 2 datatype map.  Values from
/// different partitions are always distinct; named datatypes from different
/// partitions are disjoint.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Partition {
    Numeric,
    Float32,
    Float64,
    Strings,
    Boolean,
    Uri,
    HexBinary,
    Base64Binary,
    Time,
    Other,
}

/// A recognised named datatype.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct NamedDt {
    /// Exact OWL datatype identity. Structural fields alone are lossy:
    /// `real`/`rational`/`decimal`, the XML name family, and the temporal
    /// datatypes can share all fields while denoting different value spaces.
    kind: &'static str,
    part: Partition,
    /// numeric bounds for the integer-derived types (inclusive), if any
    min: Option<i128>,
    max: Option<i128>,
    /// values must be integers
    integral: bool,
    /// position in the string-family tower (smaller = more specific); the
    /// tower is `string ⊒ normalizedString ⊒ token ⊒ {language, Name ⊒ NCName,
    /// NMTOKEN}` — we model only the linear prefix we can order soundly
    str_level: Option<u8>,
    /// the type is exactly the two boolean values / exactly the float or
    /// double specials+finites — used for finite covers
    finite_bool: bool,
}

use super::iri::{
    OWL_NS, OWL_RATIONAL_IRI, OWL_REAL_IRI, RDF_NS, RDF_PLAIN_LITERAL_IRI, RDF_XML_LITERAL_IRI,
    RDFS_LITERAL_IRI, RDFS_NS, XSD_NS,
};

/// Resolve a datatype or facet token using the four standard OWL 2 prefixes
/// (`owl`, `rdf`, `rdfs`, `xsd`), strictly distinguishing `<FullIRI>` (kept
/// verbatim, never prefix-expanded) from abbreviated `prefix:local` spellings.
fn resolve_standard_iri(name: &str) -> Cow<'_, str> {
    let raw = name.trim();
    if let Some(inner) = raw.strip_prefix('<').and_then(|value| value.strip_suffix('>')) {
        return Cow::Borrowed(inner);
    }
    if let Some((prefix, local)) = raw.split_once(':') {
        if !local.starts_with('=') && !local.starts_with("//") {
            let ns = match prefix {
                "xsd" => Some(XSD_NS),
                "owl" => Some(OWL_NS),
                "rdf" => Some(RDF_NS),
                "rdfs" => Some(RDFS_NS),
                _ => None,
            };
            if let Some(base) = ns {
                return Cow::Owned(format!("{base}{local}"));
            }
        }
    }
    Cow::Borrowed(raw)
}

/// Return the canonical key of a datatype strictly by its resolved absolute IRI.
/// Abbreviated spellings such as `"xsd:integer"` or `"rdfs:Literal"` never match
/// here — callers must resolve source tokens first so user full IRIs such as
/// `<xsd:integer>` or `<rdfs:Literal>` are never confused with built-ins.
pub(crate) fn builtin_datatype_key_abs(abs_iri: &str) -> Option<&'static str> {
    if let Some(local) = abs_iri.strip_prefix(XSD_NS) {
        // W7: under `--unknown-datatypes=free` the XSD datatypes outside the
        // OWL 2 datatype map are fresh datatypes like any user IRI: no
        // partition, no lexical space, opaque literals.
        if matches!(
            local,
            "date" | "time" | "gYear" | "gMonth" | "gDay" | "gYearMonth" | "gMonthDay" | "duration"
        ) && super::conformance::unknown_datatypes_free()
        {
            return None;
        }
        return match local {
            "decimal" => Some("decimal"),
            "float" => Some("float"),
            "double" => Some("double"),
            "integer" => Some("integer"),
            "nonNegativeInteger" => Some("nonNegativeInteger"),
            "positiveInteger" => Some("positiveInteger"),
            "nonPositiveInteger" => Some("nonPositiveInteger"),
            "negativeInteger" => Some("negativeInteger"),
            "long" => Some("long"),
            "int" => Some("int"),
            "short" => Some("short"),
            "byte" => Some("byte"),
            "unsignedLong" => Some("unsignedLong"),
            "unsignedInt" => Some("unsignedInt"),
            "unsignedShort" => Some("unsignedShort"),
            "unsignedByte" => Some("unsignedByte"),
            "string" => Some("string"),
            "normalizedString" => Some("normalizedString"),
            "token" => Some("token"),
            "language" => Some("language"),
            "Name" => Some("Name"),
            "NCName" => Some("NCName"),
            "NMTOKEN" => Some("NMTOKEN"),
            "boolean" => Some("boolean"),
            "anyURI" => Some("anyURI"),
            "hexBinary" => Some("hexBinary"),
            "base64Binary" => Some("base64Binary"),
            "dateTime" => Some("dateTime"),
            "dateTimeStamp" => Some("dateTimeStamp"),
            "date" => Some("date"),
            "time" => Some("time"),
            "gYear" => Some("gYear"),
            "gMonth" => Some("gMonth"),
            "gDay" => Some("gDay"),
            "gYearMonth" => Some("gYearMonth"),
            "gMonthDay" => Some("gMonthDay"),
            "duration" => Some("duration"),
            _ => None,
        };
    }
    match abs_iri {
        OWL_REAL_IRI => Some("real"),
        OWL_RATIONAL_IRI => Some("rational"),
        RDFS_LITERAL_IRI => Some("rdfs:Literal"),
        RDF_PLAIN_LITERAL_IRI => Some("rdf:PlainLiteral"),
        RDF_XML_LITERAL_IRI => Some("XMLLiteral"),
        _ => None,
    }
}

/// Return the canonical key of a datatype token (resolving standard prefixes
/// only on unbracketed abbreviated names; `<FullIRI>` is matched verbatim).
fn builtin_datatype_key(name: &str) -> Option<&'static str> {
    builtin_datatype_key_abs(resolve_standard_iri(name).as_ref())
}

/// Canonical token written after `^^` for a parsed literal whose datatype has
/// resolved to `abs_iri`. Standard OWL 2 built-in datatypes use their canonical
/// CURIE (`xsd:integer`, `xsd:float`, `owl:real`, `rdf:PlainLiteral`, ...),
/// matching generated finite-cover literals and backend datatype parsers; every
/// non-builtin or user datatype (including user `<xsd:integer>` and free
/// `<http://www.w3.org/2001/XMLSchema#date>`) stays wrapped in `<...>` so it
/// can never collide with a built-in datatype and dual spellings unify.
pub(crate) fn canonical_literal_datatype_token(abs_iri: &str) -> String {
    if let Some(key) = builtin_datatype_key_abs(abs_iri) {
        return match key {
            "real" => "owl:real".to_string(),
            "rational" => "owl:rational".to_string(),
            "rdfs:Literal" => "rdfs:Literal".to_string(),
            "rdf:PlainLiteral" => "rdf:PlainLiteral".to_string(),
            "XMLLiteral" => "rdf:XMLLiteral".to_string(),
            xsd_local => format!("xsd:{xsd_local}"),
        };
    }
    format!("<{abs_iri}>")
}

/// Whether a source datatype token is `rdfs:Literal`, the top data range
/// whose value space contains every data value.
pub(crate) fn is_top_data_range(name: &str) -> bool {
    builtin_datatype_key(name) == Some("rdfs:Literal")
}

/// Whether a source datatype token resolves to `rdfs:Literal` under `prefixes`.
pub(crate) fn is_top_data_range_with_prefixes(
    name: &str,
    prefixes: &BTreeMap<String, String>,
) -> bool {
    super::iri::resolve_equals(name, prefixes, RDFS_LITERAL_IRI)
}

/// Canonical, collision-free key for an already-resolved absolute datatype IRI
/// in the internal `__dt__` symbol space.
pub(crate) fn datatype_concept_key_abs(abs_iri: &str) -> String {
    if let Some(key) = builtin_datatype_key_abs(abs_iri) {
        return match key {
            "rdfs:Literal" => "Literal".to_string(),
            "rdf:PlainLiteral" => "PlainLiteral".to_string(),
            other => other.to_string(),
        };
    }
    let mut encoded = String::with_capacity(abs_iri.len() * 2);
    for byte in abs_iri.as_bytes() {
        use std::fmt::Write;
        let _ = write!(encoded, "{byte:02x}");
    }
    format!("iri__{}_{}", abs_iri.len(), encoded)
}

/// Canonical, collision-free key for a datatype token resolved under `prefixes`.
pub(crate) fn datatype_concept_key_with_prefixes(
    name: &str,
    prefixes: &BTreeMap<String, String>,
) -> String {
    let abs = super::iri::resolve_token_or_self(name, prefixes);
    datatype_concept_key_abs(abs.as_ref())
}

/// Canonical, collision-free key for a named data range in the internal
/// `__dt__` symbol space. Known builtins retain the historical compact key;
/// every other source token is resolved with standard prefixes and encoded
/// byte-for-byte instead of losing its namespace through `short_base`.
pub(crate) fn datatype_concept_key(name: &str) -> String {
    let abs = resolve_standard_iri(name);
    datatype_concept_key_abs(abs.as_ref())
}

fn builtin_facet_key(name: &str) -> Option<&'static str> {
    let abs = resolve_standard_iri(name);
    let local = abs.strip_prefix(XSD_NS)?;
    match local {
        "minInclusive" => Some("minInclusive"),
        "minExclusive" => Some("minExclusive"),
        "maxInclusive" => Some("maxInclusive"),
        "maxExclusive" => Some("maxExclusive"),
        _ => None,
    }
}

fn named_dt(name: &str) -> Option<NamedDt> {
    let local = builtin_datatype_key(name)?;
    named_dt_kind(local)
}

fn named_dt_kind(local: &str) -> Option<NamedDt> {
    let n = |kind: &'static str, min: Option<i128>, max: Option<i128>| NamedDt {
        kind,
        part: Partition::Numeric,
        min,
        max,
        integral: true,
        str_level: None,
        finite_bool: false,
    };
    let s = |kind: &'static str, lvl: u8| NamedDt {
        kind,
        part: Partition::Strings,
        min: None,
        max: None,
        integral: false,
        str_level: Some(lvl),
        finite_bool: false,
    };
    Some(match local {
        // owl:real / owl:rational / xsd:decimal: unbounded, non-integral
        "real" | "rational" | "decimal" => NamedDt {
            kind: match local {
                "real" => "real",
                "rational" => "rational",
                _ => "decimal",
            },
            part: Partition::Numeric,
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: false,
        },
        // OWL gives each IEEE width its own disjoint value space.
        "float" | "double" => NamedDt {
            kind: if local == "float" { "float" } else { "double" },
            part: if local == "float" { Partition::Float32 } else { Partition::Float64 },
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: false,
        },
        "integer" => n("integer", None, None),
        "nonNegativeInteger" => n("nonNegativeInteger", Some(0), None),
        "positiveInteger" => n("positiveInteger", Some(1), None),
        "nonPositiveInteger" => n("nonPositiveInteger", None, Some(0)),
        "negativeInteger" => n("negativeInteger", None, Some(-1)),
        "long" => n("long", Some(i64::MIN as i128), Some(i64::MAX as i128)),
        "int" => n("int", Some(i32::MIN as i128), Some(i32::MAX as i128)),
        "short" => n("short", Some(i16::MIN as i128), Some(i16::MAX as i128)),
        "byte" => n("byte", Some(i8::MIN as i128), Some(i8::MAX as i128)),
        "unsignedLong" => n("unsignedLong", Some(0), Some(u64::MAX as i128)),
        "unsignedInt" => n("unsignedInt", Some(0), Some(u32::MAX as i128)),
        "unsignedShort" => n("unsignedShort", Some(0), Some(u16::MAX as i128)),
        "unsignedByte" => n("unsignedByte", Some(0), Some(u8::MAX as i128)),
        // `rdf:PlainLiteral`: every string, with or without a language tag
        // (OWL 2 Structural Specification, section 4.3).
        "PlainLiteral" | "rdf:PlainLiteral" => s("PlainLiteral", 4),
        "string" => s("string", 3),
        "normalizedString" => s("normalizedString", 2),
        "token" => s("token", 1),
        "language" => s("language", 0),
        "Name" => s("Name", 0),
        "NCName" => s("NCName", 0),
        "NMTOKEN" => s("NMTOKEN", 0),
        "boolean" => NamedDt {
            kind: "boolean",
            part: Partition::Boolean,
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: true,
        },
        // RDF Concepts: the XML-value space of rdf:XMLLiteral is disjoint from
        // the value space of every other datatype of the map.
        "XMLLiteral" => NamedDt {
            kind: "XMLLiteral",
            part: Partition::Other,
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: false,
        },
        "anyURI" => NamedDt {
            kind: "anyURI",
            part: Partition::Uri,
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: false,
        },
        "hexBinary" => NamedDt {
            kind: "hexBinary",
            part: Partition::HexBinary,
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: false,
        },
        "base64Binary" => NamedDt {
            kind: "base64Binary",
            part: Partition::Base64Binary,
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: false,
        },
        "dateTime" | "dateTimeStamp" | "date" | "time" | "gYear" | "gMonth" | "gDay"
        | "gYearMonth" | "gMonthDay" | "duration" => NamedDt {
            kind: match local {
                "dateTime" => "dateTime",
                "dateTimeStamp" => "dateTimeStamp",
                "date" => "date",
                "time" => "time",
                "gYear" => "gYear",
                "gMonth" => "gMonth",
                "gDay" => "gDay",
                "gYearMonth" => "gYearMonth",
                "gMonthDay" => "gMonthDay",
                _ => "duration",
            },
            part: Partition::Time,
            min: None,
            max: None,
            integral: false,
            str_level: None,
            finite_bool: false,
        },
        _ => return None,
    })
}

/// Position of a string-family datatype in the chain
/// language ⊂ NCName ⊂ Name ⊂ NMTOKEN ⊂ token ⊂ normalizedString ⊂ string ⊂
/// rdf:PlainLiteral.
fn string_chain_rank(kind: &str) -> Option<u8> {
    Some(match kind {
        "language" => 0,
        "NCName" => 1,
        "Name" => 2,
        "NMTOKEN" => 3,
        "token" => 4,
        "normalizedString" => 5,
        "string" => 6,
        "PlainLiteral" => 7,
        _ => return None,
    })
}

/// Parse a literal token: `"lex"`, `"lex"@lang`, `"lex"^^dt`.
/// Returns the value and the datatype name (None = plain literal).
fn parse_literal(tok: &str) -> Option<(Val, Option<String>)> {
    let tok = tok.trim();
    if !tok.starts_with('"') {
        return None;
    }
    let close = tok.rfind('"')?;
    if close == 0 {
        return None;
    }
    let lex = &tok[1..close];
    let rest = &tok[close + 1..];
    if rest.is_empty() {
        return Some((Val::Str(lex.to_string(), None), None));
    }
    if let Some(lang) = rest.strip_prefix('@') {
        return Some((
            Val::Str(lex.to_string(), Some(lang.to_ascii_lowercase())),
            None,
        ));
    }
    let dt = rest.strip_prefix("^^")?.to_string();
    let builtin = builtin_datatype_key(&dt);
    let val = match builtin {
        Some("boolean") => match lex {
            "true" | "1" => Val::Bool(true),
            "false" | "0" => Val::Bool(false),
            _ => return Some((Val::Opaque(tok.to_string()), Some(dt))),
        },
        Some("string") => Val::Str(lex.to_string(), None),
        // `"s@t"^^rdf:PlainLiteral` is the string `s` with language tag `t`
        // (`"s@"` has no tag); a form without `@` or with an ill-formed tag is
        // outside the lexical space and stays opaque.
        Some("rdf:PlainLiteral") => match lex.rfind('@') {
            Some(at) if at + 1 == lex.len() => Val::Str(lex[..at].to_string(), None),
            Some(at) if oxilangtag::LanguageTag::parse(&lex[at + 1..]).is_ok() => {
                Val::Str(lex[..at].to_string(), Some(lex[at + 1..].to_ascii_lowercase()))
            }
            _ => Val::Opaque(tok.to_string()),
        },
        // XSD 1.1 section 3.3.17.2: the lexical mapping of `xsd:anyURI` is the
        // identity mapping (no XML whiteSpace pre-normalization in OWL 2).
        Some("anyURI") => Val::Uri(lex.to_string()),
        // The lexical space of `rdf:XMLLiteral` is exclusive canonical XML
        // (RDF Concepts 5.1), so two literals denote one value iff their
        // lexical forms are equal. Conformance rejects a form it decides is
        // not canonical; a form it cannot decide stays opaque.
        Some("XMLLiteral") => match xml_canonical(lex) {
            Some(true) => Val::Xml(lex.to_string()),
            _ => {
            let abs_dt = resolve_standard_iri(&dt);
            Val::Opaque(format!("\"{lex}\"^^<{abs_dt}>"))
        }
        },
        Some("dateTime" | "dateTimeStamp") => super::datetime_value::parse(
            lex, builtin == Some("dateTimeStamp"),
        ).map(Val::DateTime).unwrap_or_else(|| Val::Opaque(tok.to_string())),
        // OWL 2 section 5.7 checks derived-string lexical forms directly
        // against their XSD 1.1 lexical spaces without XML whiteSpace
        // pre-normalization: valid members denote the same string in
        // `xsd:string`; malformed or undecided (non-ASCII name) forms stay opaque.
        Some(kind @ ("normalizedString" | "token" | "language" | "Name" | "NCName" | "NMTOKEN")) => {
            match derived_string_member(kind, lex) {
                Some(true) => Val::Str(lex.to_string(), None),
                _ => {
                    let abs_dt = resolve_standard_iri(&dt);
                    Val::Opaque(format!("\"{lex}\"^^<{abs_dt}>"))
                }
            }
        }
        Some("hexBinary") => parse_hex_binary(lex)
            .map(Val::HexBinary)
            .unwrap_or_else(|| {
                let abs_dt = resolve_standard_iri(&dt);
                Val::Opaque(format!("\"{lex}\"^^<{abs_dt}>"))
            }),
        Some("base64Binary") => parse_base64_binary(lex)
            .map(Val::Base64Binary)
            .unwrap_or_else(|| {
                let abs_dt = resolve_standard_iri(&dt);
                Val::Opaque(format!("\"{lex}\"^^<{abs_dt}>"))
            }),
        // OWL uses IEEE binary32/binary64 value spaces.  Parsing a decimal
        // lexical form as an exact rational (or directly as f64 for xsd:float)
        // can distinguish two spellings that round to the same value. Parse
        // directly at the declared width and retain its exact identity bits.
        Some("float" | "double") => {
            if !super::conformance::lexical::ieee_float(lex) {
                Val::Opaque(tok.to_string())
            } else if builtin == Some("float") {
                let value = match lex {
                    "INF" | "+INF" => Some(f32::INFINITY), "-INF" => Some(f32::NEG_INFINITY),
                    "NaN" => Some(f32::NAN), _ => lex.parse::<f32>().ok(),
                };
                value.map(|value| Val::Float32(value.to_bits()))
                    .unwrap_or_else(|| Val::Opaque(tok.to_string()))
            } else {
                let value = match lex {
                    "INF" | "+INF" => Some(f64::INFINITY), "-INF" => Some(f64::NEG_INFINITY),
                    "NaN" => Some(f64::NAN), _ => lex.parse::<f64>().ok(),
                };
                value.map(|value| Val::Float64(value.to_bits()))
                    .unwrap_or_else(|| Val::Opaque(tok.to_string()))
            }
        },
        // owl:rational's lexical space is `numerator/denominator` (OWL 2
        // structural specification, section 4.1), e.g. "1/2", which is the
        // same value as "0.5"^^xsd:decimal (W3C test New-Feature-Rational-002).
        Some("rational") => match parse_rational_fraction(lex) {
            Some(r) => Val::Num(r),
            None => Val::Opaque(tok.to_string()),
        },
        // owl:real has no lexical space (OWL 2 section 4.1).
        Some("real") => Val::Opaque(tok.to_string()),
        Some("decimal") => {
            if super::conformance::lexical::decimal(lex) {
                parse_decimal(lex)
                    .map(Val::Num)
                    .unwrap_or_else(|| Val::Opaque(tok.to_string()))
            } else {
                Val::Opaque(tok.to_string())
            }
        }
        Some(kind) if named_dt_kind(kind).is_some_and(|d| d.part == Partition::Numeric && d.integral) => {
            if super::conformance::lexical::integer(lex, kind) {
                parse_decimal(lex)
                    .map(Val::Num)
                    .unwrap_or_else(|| Val::Opaque(tok.to_string()))
            } else {
                Val::Opaque(tok.to_string())
            }
        }
        _ => {
            let abs_dt = resolve_standard_iri(&dt);
            Val::Opaque(format!("\"{lex}\"^^<{abs_dt}>"))
        }
    };
    Some((val, Some(dt)))
}

/// Is the string `value` in the value space of the derived string type
/// `kind` (XSD 1.1 part 2, sections 3.4.1 to 3.4.7)? `None` where the
/// decision needs the full Unicode name-character classes (a non-ASCII
/// character in a name type); every other case is decided exactly.
fn derived_string_member(kind: &str, value: &str) -> Option<bool> {
    let normalized = !value.contains(['\t', '\n', '\r']);
    let collapsed = normalized && !value.starts_with(' ') && !value.ends_with(' ') && !value.contains("  ");
    let name_start = |c: char| c.is_ascii_alphabetic() || c == '_' || c == ':';
    let name_char = |c: char| name_start(c) || c.is_ascii_digit() || c == '-' || c == '.';
    match kind {
        "string" => Some(true),
        "normalizedString" => Some(normalized),
        "token" => Some(collapsed),
        _ if !collapsed => Some(false),
        _ if !value.is_ascii() => None,
        "language" => {
            let mut parts = value.split('-');
            let first = parts.next().unwrap_or("");
            let ok = (1..=8).contains(&first.len())
                && first.chars().all(|c| c.is_ascii_alphabetic())
                && parts.all(|part| (1..=8).contains(&part.len()) && part.chars().all(|c| c.is_ascii_alphanumeric()));
            Some(ok)
        }
        "NMTOKEN" => Some(!value.is_empty() && value.chars().all(name_char)),
        "Name" => Some(value.chars().next().is_some_and(name_start) && value.chars().all(name_char)),
        "NCName" => Some(
            value.chars().next().is_some_and(name_start)
                && value.chars().all(name_char)
                && !value.contains(':'),
        ),
        _ => None,
    }
}

/// Convert `(neg, mag)` into a signed `i128`, supporting the full `i128::MIN..=i128::MAX` range.
fn u128_to_signed_i128(neg: bool, mag: u128) -> Option<i128> {
    if neg {
        if mag == (i128::MAX as u128) + 1 {
            Some(i128::MIN)
        } else if mag <= i128::MAX as u128 {
            Some(-(mag as i128))
        } else {
            None
        }
    } else if mag <= i128::MAX as u128 {
        Some(mag as i128)
    } else {
        None
    }
}

/// owl:rational lexical form `[\-+]?[0-9]+/[0-9]*[1-9][0-9]*` → rational
/// (`None` on overflow, a zero denominator or any other form).
fn parse_rational_fraction(s: &str) -> Option<Rat> {
    let (num, den) = s.split_once('/')?;
    let neg = num.starts_with('-');
    let num_digits = num.strip_prefix(['+', '-']).unwrap_or(num);
    if num_digits.is_empty() || den.is_empty()
        || !num_digits.bytes().all(|b| b.is_ascii_digit())
        || !den.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let mut n: u128 = 0;
    for b in num_digits.bytes() {
        n = n.checked_mul(10)?.checked_add((b - b'0') as u128)?;
    }
    let mut d: i128 = 0;
    for b in den.bytes() {
        d = d.checked_mul(10)?.checked_add((b - b'0') as i128)?;
    }
    if d == 0 {
        return None;
    }
    Rat::new(u128_to_signed_i128(neg, n)?, d)
}

/// Exact decimal/integer lexical → rational (handles sign, fraction, and
/// exponent forms `1.5E2`; `None` on overflow or junk).
fn parse_decimal(s: &str) -> Option<Rat> {
    let (mant, exp) = match s.find(['e', 'E']) {
        Some(i) => (&s[..i], s[i + 1..].parse::<i32>().ok()?),
        None => (s, 0),
    };
    let (int_part, frac_part) = match mant.find('.') {
        Some(i) => (&mant[..i], &mant[i + 1..]),
        None => (mant, ""),
    };
    let neg = int_part.starts_with('-');
    let int_digits = int_part.strip_prefix(['+', '-']).unwrap_or(int_part);
    if int_digits.is_empty() && frac_part.is_empty() {
        return None;
    }
    if !int_digits.chars().all(|c| c.is_ascii_digit())
        || !frac_part.chars().all(|c| c.is_ascii_digit())
    {
        return None;
    }
    let mut mag: u128 = 0;
    for c in int_digits.chars().chain(frac_part.chars()) {
        mag = mag.checked_mul(10)?.checked_add((c as u8 - b'0') as u128)?;
    }
    let mut den: i128 = 1;
    for _ in 0..frac_part.len() {
        den = den.checked_mul(10)?;
    }
    // apply the exponent
    let mut e = exp;
    if mag == 0 {
        while e < 0 {
            den = den.checked_mul(10)?;
            e += 1;
        }
        return Rat::new(0, den);
    }
    while e > 0 {
        mag = mag.checked_mul(10)?;
        e -= 1;
    }
    while e < 0 {
        den = den.checked_mul(10)?;
        e += 1;
    }
    let num = u128_to_signed_i128(neg, mag)?;
    Rat::new(num, den)
}

/// Decode an exactly validated integral SWRL numeric value.
pub(crate) fn exact_swrl_integer(token: &str) -> Option<i128> {
    if swrl_numeric_relation("http://www.w3.org/2003/11/swrlb#equal", &[token, token]) != Some(true) {
        return None;
    }
    let (Val::Num(value), _) = parse_literal(token)? else { return None };
    value.is_integer().then_some(value.num)
}

pub(crate) fn integer_datatype_bounds(name: &str) -> Option<(Option<i128>, Option<i128>)> {
    let datatype = named_dt_kind(builtin_datatype_key(name)?)?;
    datatype.integral.then_some((datatype.min, datatype.max))
}

pub(crate) enum IntegerPredicate {
    Minimum(i128), Maximum(i128), Equal(i128), NotEqual(i128), Always, Never,
}

/// Exact restriction of a numeric comparison to mathematical integers.
/// Fractional decimal thresholds use floor/ceiling, including negative values.
pub(crate) fn swrl_integer_predicate(operator: &str, token: &str) -> Option<IntegerPredicate> {
    if swrl_numeric_relation("http://www.w3.org/2003/11/swrlb#equal", &[token, token]) != Some(true) {
        return None;
    }
    let (Val::Num(value), _) = parse_literal(token)? else { return None };
    let floor = value.num.div_euclid(value.den);
    let integral = value.is_integer();
    let ceiling = || if integral { Some(floor) } else { floor.checked_add(1) };
    Some(match operator {
        "lessThan" => IntegerPredicate::Maximum(ceiling()?.checked_sub(1)?),
        "lessThanOrEqual" => IntegerPredicate::Maximum(floor),
        "greaterThan" => IntegerPredicate::Minimum(floor.checked_add(1)?),
        "greaterThanOrEqual" => IntegerPredicate::Minimum(ceiling()?),
        "equal" if integral => IntegerPredicate::Equal(value.num),
        "equal" => IntegerPredicate::Never,
        "notEqual" if integral => IntegerPredicate::NotEqual(value.num),
        "notEqual" => IntegerPredicate::Always,
        _ => return None,
    })
}

/// A facet-restricted numeric interval (the decidable core of
/// `DatatypeRestriction` over numeric base types).
#[derive(Clone, Debug)]
struct NumRange {
    /// Base datatype of the restriction. Bounds alone cannot distinguish a
    /// decimal interval from a rational/real interval with the same endpoints.
    base_kind: &'static str,
    integral: bool,
    min: Option<(Rat, bool)>, // (bound, inclusive)
    max: Option<(Rat, bool)>,
}

/// Closed interval of representable IEEE values, ordered by bit rank.
/// Signed zeros have adjacent ranks but compare equal for bounding facets.
/// NaN is separate and is excluded by every bounding facet (XSD 1.1 §3.3.4).
#[derive(Clone, Debug)]
struct FloatRange {
    part: Partition,
    lo: u64,
    hi: u64,
    nan: bool,
}

impl FloatRange {
    fn sign(part: Partition) -> u64 {
        if part == Partition::Float32 { 1 << 31 } else { 1 << 63 }
    }
    fn rank(bits: u64, part: Partition) -> u64 {
        let sign = Self::sign(part);
        if bits & sign != 0 { (!bits) & (sign | (sign - 1)) } else { bits | sign }
    }
    /// Inverse of [`FloatRange::rank`].
    fn unrank(rank: u64, part: Partition) -> u64 {
        let sign = Self::sign(part);
        if rank & sign != 0 { rank & !sign } else { (!rank) & (sign | (sign - 1)) }
    }
    fn full(part: Partition) -> Self {
        let inf = if part == Partition::Float32 { 0x7f800000 } else { 0x7ff0000000000000 };
        Self { part, lo: Self::rank(inf | Self::sign(part), part),
            hi: Self::rank(inf, part), nan: true }
    }
    fn empty(&self) -> bool { self.lo > self.hi && !self.nan }
    fn value_bits(&self, value: &Val) -> Option<(u64, bool)> {
        match value {
            Val::Float32(bits) if self.part == Partition::Float32 =>
                Some((*bits as u64, f32::from_bits(*bits).is_nan())),
            Val::Float64(bits) if self.part == Partition::Float64 =>
                Some((*bits, f64::from_bits(*bits).is_nan())),
            _ => None,
        }
    }
    fn restrict(&mut self, facet: &str, value: &Val) -> Option<()> {
        if !matches!(facet, "minInclusive" | "minExclusive" | "maxInclusive" | "maxExclusive") {
            return None;
        }
        let (bits, nan) = self.value_bits(value)?;
        self.nan = false;
        if nan { self.lo = 1; self.hi = 0; return Some(()); }
        let rank = Self::rank(bits, self.part);
        let sign = Self::sign(self.part);
        let zero = bits & (sign - 1) == 0;
        let lower = if zero { sign - 1 } else { rank };
        let upper = if zero { sign } else { rank };
        match facet {
            "minInclusive" => self.lo = self.lo.max(lower),
            "minExclusive" => self.lo = self.lo.max(upper + 1),
            "maxInclusive" => self.hi = self.hi.min(upper),
            "maxExclusive" => self.hi = self.hi.min(lower - 1),
            _ => unreachable!(),
        }
        Some(())
    }
    fn contains(&self, value: &Val) -> Option<bool> {
        if let Some((bits, nan)) = self.value_bits(value) {
            let rank = Self::rank(bits, self.part);
            Some(if nan { self.nan } else { self.lo <= rank && rank <= self.hi })
        } else { val_partition(value).map(|_| false) }
    }
    fn subset(&self, other: &Self) -> bool {
        self.empty() || (self.part == other.part && (!self.nan || other.nan)
            && (self.lo > self.hi || (other.lo <= self.lo && self.hi <= other.hi)))
    }
    fn disjoint(&self, other: &Self) -> bool {
        self.part != other.part || (!(self.nan && other.nan)
            && (self.lo > self.hi || other.lo > other.hi || self.hi < other.lo || other.hi < self.lo))
    }
}

/// A parsed data range.
#[derive(Clone, Debug)]
enum DRange {
    /// a recognised named datatype
    Named(NamedDt),
    /// one of the ⊤ data ranges (`rdfs:Literal`)
    Top,
    /// numeric interval (facet restriction over a numeric base)
    Num(NumRange),
    /// IEEE interval, separate from the real/decimal value space.
    Float(FloatRange),
    /// `xsd:dateTime` facet interval: an interval of instants for the
    /// timezoned values and one of local times for the untimezoned ones.
    Time(time::TimeRange),
    /// explicit enumeration
    OneOf(Vec<Val>),
    /// A regular language of untagged strings: a pattern or length facet
    /// over `xsd:string`, or a cell of such ranges (`strlang`).
    Lang(std::sync::Arc<strlang::Lang>),
    /// Complement in the data-value universe, with unknown decisions retained.
    Complement(Box<DRange>),
    /// `DataUnionOf`: a value is in the union iff it is in some member.
    Union(Vec<DRange>),
    /// `DataIntersectionOf` whose members are not facet intervals of one
    /// base: a value is in it iff it is in every member.
    Intersection(Vec<DRange>),
    /// recognised structure but no decision support — emit nothing
    Unknown,
}

fn range_of_named(name: &str) -> DRange {
    if builtin_datatype_key(name) == Some("rdfs:Literal") {
        return DRange::Top;
    }
    match named_dt(name) {
        Some(d) => DRange::Named(d),
        None => DRange::Unknown,
    }
}

/// Interpret a key that has already passed through `datatype_concept_key`.
/// Exact standard source spellings are also accepted for compatibility with
/// clause streams produced by older frontends.  Arbitrary prefixed names are
/// never reduced to their local suffix.
fn range_of_internal_name(name: &str) -> DRange {
    if matches!(name, "Literal" | "rdfs:Literal") {
        return DRange::Top;
    }
    if name.starts_with("iri__") {
        return DRange::Unknown;
    }
    if let Some(datatype) = named_dt_kind(name).or_else(|| named_dt(name)) {
        DRange::Named(datatype)
    } else {
        DRange::Unknown
    }
}

/// Parse the canonical text of a complex range (`__dt__c__…`) back into a
/// structured `DRange`.  The text is the s-expression the frontend serialised.
fn parse_complex(text: &str) -> DRange {
    // Only texts with a string facet are cached: their languages are costly
    // to build, and every other range parses in time linear in its text.
    let cached = text.contains("attern") || text.contains("ength");
    static CACHE: std::sync::OnceLock<std::sync::Mutex<std::collections::HashMap<String, DRange>>> =
        std::sync::OnceLock::new();
    if cached {
        if let Some(found) = CACHE.get_or_init(Default::default).lock().unwrap().get(text) {
            return found.clone();
        }
    }
    let mut p = Parser::new(text);
    let mut range = match p.parse() {
        Ok(node) => range_from_node(&node),
        Err(_) => DRange::Unknown,
    };
    // A Boolean combination that holds untagged strings only and has a
    // language operand is that language (the string cells are named so).
    if !matches!(range, DRange::Lang(_)) && has_language(&range) {
        if let Some((lang, false)) = string_side(&range) {
            range = DRange::Lang(lang);
        }
    }
    if cached {
        CACHE.get_or_init(Default::default).lock().unwrap().insert(text.to_string(), range.clone());
    }
    range
}

/// `d` has a string language among its operands.
fn has_language(d: &DRange) -> bool {
    match d {
        DRange::Lang(_) => true,
        DRange::Union(members) | DRange::Intersection(members) => members.iter().any(has_language),
        DRange::Complement(inner) => has_language(inner),
        _ => false,
    }
}

/// Walk a node's arguments, re-gluing the string-atom + `^^dt`/`@lang`
/// sibling pairs the tokeniser splits, into plain atom tokens.  `None` when a
/// non-atomic argument appears.
fn glued_atoms(args: &[Node]) -> Option<Vec<String>> {
    let refs: Vec<&Node> = args.iter().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < refs.len() {
        if let Some((lit, used)) = super::parse::glue_literal(&refs, i) {
            out.push(lit);
            i += used;
        } else {
            out.push(refs[i].as_atom()?.to_string());
            i += 1;
        }
    }
    Some(out)
}

fn range_from_node(node: &Node) -> DRange {
    match node {
        Node::Atom(s) => range_of_named(s),
        Node::List(h, args) => match *h {
            // Intersection of facet intervals of one base: the conjunction of
            // their facets (exact for IEEE ranks and for decimal intervals).
            "DataIntersectionOf" if args.len() >= 2 => {
                let members: Vec<DRange> = args.iter().map(range_from_node).collect();
                // dateTime facet intervals, the two named types and the
                // complement of `xsd:dateTimeStamp` (the untimezoned values)
                // intersect axis by axis.
                if members.iter().any(|m| matches!(m, DRange::Time(_) | DRange::Complement(_))) {
                    if let Some(parts) = members.iter().map(time_component).collect::<Option<Vec<_>>>() {
                        let mut range = time::TimeRange::date_time();
                        for part in &parts {
                            range = range.intersect(part);
                        }
                        return DRange::Time(range);
                    }
                }
                match &members[0] {
                    DRange::Float(first) => {
                        let mut range = first.clone();
                        for member in &members[1..] {
                            let DRange::Float(other) = member else { return DRange::Intersection(members) };
                            if other.part != range.part { return DRange::Intersection(members); }
                            range.lo = range.lo.max(other.lo);
                            range.hi = range.hi.min(other.hi);
                            range.nan = range.nan && other.nan;
                        }
                        DRange::Float(range)
                    }
                    DRange::Num(first) => {
                        let mut range = first.clone();
                        for member in &members[1..] {
                            let DRange::Num(other) = member else { return DRange::Intersection(members) };
                            if other.base_kind != range.base_kind { return DRange::Intersection(members); }
                            let tighter_lo = match (&range.min, &other.min) {
                                (None, b) => b.clone(),
                                (a, None) => a.clone(),
                                (Some(a), Some(b)) => match rat_cmp(&a.0, &b.0) {
                                    Some(std::cmp::Ordering::Less) => Some(*b),
                                    Some(std::cmp::Ordering::Greater) => Some(*a),
                                    Some(std::cmp::Ordering::Equal) => Some((a.0, a.1 && b.1)),
                                    None => return DRange::Unknown,
                                },
                            };
                            let tighter_hi = match (&range.max, &other.max) {
                                (None, b) => b.clone(),
                                (a, None) => a.clone(),
                                (Some(a), Some(b)) => match rat_cmp(&a.0, &b.0) {
                                    Some(std::cmp::Ordering::Less) => Some(*a),
                                    Some(std::cmp::Ordering::Greater) => Some(*b),
                                    Some(std::cmp::Ordering::Equal) => Some((a.0, a.1 && b.1)),
                                    None => return DRange::Unknown,
                                },
                            };
                            range.min = tighter_lo;
                            range.max = tighter_hi;
                        }
                        DRange::Num(range)
                    }
                    _ => DRange::Intersection(members),
                }
            }
            "DataUnionOf" if args.len() >= 2 =>
                DRange::Union(args.iter().map(range_from_node).collect()),
            "DataComplementOf" if args.len() == 1 =>
                DRange::Complement(Box::new(range_from_node(&args[0]))),
            "DataOneOf" => {
                let toks = match glued_atoms(args) {
                    Some(t) => t,
                    None => return DRange::Unknown,
                };
                let mut vals = Vec::new();
                for t in &toks {
                    match parse_literal(t) {
                        Some((v, _)) => vals.push(v),
                        None => return DRange::Unknown,
                    }
                }
                DRange::OneOf(vals)
            }
            "DatatypeRestriction" => {
                let toks = match glued_atoms(args) {
                    Some(t) => t,
                    None => return DRange::Unknown,
                };
                let base = match toks.first() {
                    Some(b) => b.as_str(),
                    None => return DRange::Unknown,
                };
                if let Some(mut range) = named_dt(base).as_ref().and_then(named_time_range) {
                    if (toks.len() - 1) % 2 != 0 { return DRange::Unknown; }
                    for pair in toks[1..].chunks_exact(2) {
                        let Some(facet) = builtin_facet_key(&pair[0]) else { return DRange::Unknown; };
                        let Some((Val::DateTime(value), _)) = parse_literal(&pair[1]) else { return DRange::Unknown; };
                        if range.restrict(facet, &value).is_none() { return DRange::Unknown; }
                    }
                    return DRange::Time(range);
                }
                if let Some(bd) = named_dt(base).filter(|d| matches!(d.part, Partition::Float32 | Partition::Float64)) {
                    let mut range = FloatRange::full(bd.part);
                    if (toks.len() - 1) % 2 != 0 { return DRange::Unknown; }
                    for pair in toks[1..].chunks_exact(2) {
                        let Some(facet) = builtin_facet_key(&pair[0]) else { return DRange::Unknown; };
                        let Some((value, _)) = parse_literal(&pair[1]) else { return DRange::Unknown; };
                        if range.restrict(facet, &value).is_none() { return DRange::Unknown; }
                    }
                    return DRange::Float(range);
                }
                if named_dt(base).is_some_and(|d| d.kind == "string") {
                    return string_facets(&toks[1..]).map_or(DRange::Unknown, DRange::Lang);
                }
                let bd = match named_dt(base) {
                    // Facet restrictions over IEEE float/double need a
                    // representability-aware interval domain; `NumRange` is a
                    // mathematical-rational interval and cannot encode them.
                    Some(d)
                        if d.part == Partition::Numeric
                            && !matches!(d.kind, "float" | "double") =>
                    {
                        d
                    }
                    _ => return DRange::Unknown,
                };
                let mut r = NumRange {
                    base_kind: bd.kind,
                    integral: bd.integral,
                    min: bd.min.map(|m| (Rat::from_int(m), true)),
                    max: bd.max.map(|m| (Rat::from_int(m), true)),
                };
                let mut i = 1;
                while i < toks.len() {
                    let facet = match builtin_facet_key(&toks[i]) {
                        Some(facet) => facet,
                        None => return DRange::Unknown,
                    };
                    let lit = match toks.get(i + 1) {
                        Some(l) => l.as_str(),
                        None => return DRange::Unknown,
                    };
                    let v = match parse_literal(lit) {
                        Some((Val::Num(rv), _)) => rv,
                        _ => return DRange::Unknown,
                    };
                    // At equal endpoints an exclusive bound is the tighter one
                    // (e.g. `nonNegativeInteger minExclusive 0` excludes 0).
                    // Never fall back to "not tighter" on comparison failure.
                    let tighter_min =
                        |cur: &Option<(Rat, bool)>, nb: (Rat, bool)| -> Option<Option<(Rat, bool)>> {
                            Some(match cur {
                                None => Some(nb),
                                Some((c, incl)) => match rat_cmp(c, &nb.0)? {
                                    std::cmp::Ordering::Less => Some(nb),
                                    std::cmp::Ordering::Greater => *cur,
                                    std::cmp::Ordering::Equal => Some((*c, *incl && nb.1)),
                                },
                            })
                        };
                    let tighter_max =
                        |cur: &Option<(Rat, bool)>, nb: (Rat, bool)| -> Option<Option<(Rat, bool)>> {
                            Some(match cur {
                                None => Some(nb),
                                Some((c, incl)) => match rat_cmp(&nb.0, c)? {
                                    std::cmp::Ordering::Less => Some(nb),
                                    std::cmp::Ordering::Greater => *cur,
                                    std::cmp::Ordering::Equal => Some((*c, *incl && nb.1)),
                                },
                            })
                        };
                    match facet {
                        "minInclusive" => match tighter_min(&r.min, (v, true)) {
                            Some(m) => r.min = m,
                            None => return DRange::Unknown,
                        },
                        "minExclusive" => match tighter_min(&r.min, (v, false)) {
                            Some(m) => r.min = m,
                            None => return DRange::Unknown,
                        },
                        "maxInclusive" => match tighter_max(&r.max, (v, true)) {
                            Some(m) => r.max = m,
                            None => return DRange::Unknown,
                        },
                        "maxExclusive" => match tighter_max(&r.max, (v, false)) {
                            Some(m) => r.max = m,
                            None => return DRange::Unknown,
                        },
                        _ => return DRange::Unknown, // pattern/length/…: opaque
                    }
                    i += 2;
                }
                DRange::Num(r)
            }
            _ => DRange::Unknown, // complement / unions: opaque (sound)
        },
    }
}

/// The language of `xsd:string` under `facets` (facet and literal tokens in
/// turn): the conjunction of its pattern and length facets. `None` for any
/// other facet, an ill-typed facet value, or a pattern or length outside
/// the bounds of `strlang`.
fn string_facets(facets: &[String]) -> Option<std::sync::Arc<strlang::Lang>> {
    if facets.len() % 2 != 0 {
        return None;
    }
    let mut langs: Vec<std::sync::Arc<strlang::Lang>> = Vec::new();
    let mut min_len: u32 = 0;
    let mut max_len: Option<u32> = None;
    let mut has_len = false;
    for pair in facets.chunks_exact(2) {
        let abs = resolve_standard_iri(&pair[0]);
        let facet = abs.strip_prefix(XSD_NS)?;
        let (value, _) = parse_literal(&pair[1])?;
        let count = |value: &Val| match value {
            Val::Num(n) if n.is_integer() => u32::try_from(n.num).ok(),
            _ => None,
        };
        match (facet, &value) {
            ("pattern", Val::Str(pattern, None)) => {
                langs.push(strlang::Lang::pattern(&unescaped(pattern))?);
            }
            ("length", value) => {
                let n = count(value)?;
                min_len = min_len.max(n);
                max_len = Some(max_len.map_or(n, |cur| cur.min(n)));
                has_len = true;
            }
            ("minLength", value) => {
                let n = count(value)?;
                min_len = min_len.max(n);
                has_len = true;
            }
            ("maxLength", value) => {
                let n = count(value)?;
                max_len = Some(max_len.map_or(n, |cur| cur.min(n)));
                has_len = true;
            }
            _ => return None,
        }
    }
    if has_len {
        if let Some(hi) = max_len {
            if hi < min_len {
                return Some(strlang::Lang::empty());
            }
        }
        if min_len > 0 || max_len.is_some() {
            langs.push(strlang::Lang::length(min_len, max_len)?);
        }
    }
    match langs.len() {
        0 => Some(strlang::Lang::all()),
        1 => langs.pop(),
        _ => {
            let members: Vec<&strlang::Lang> = langs.iter().map(|lang| lang.as_ref()).collect();
            strlang::Lang::combine(&members, |inside| inside.iter().all(|&inside| inside))
        }
    }
}

/// The untagged strings of `d` as a language, and whether `d` has a value
/// that is not an untagged string. `None` when either is not decided.
fn string_side(d: &DRange) -> Option<(std::sync::Arc<strlang::Lang>, bool)> {
    let none = || Some(strlang::Lang::empty());
    match d {
        DRange::Lang(lang) => Some((lang.clone(), false)),
        DRange::Top => Some((strlang::Lang::all(), true)),
        DRange::Named(datatype) if datatype.part == Partition::Strings => match datatype.kind {
            "PlainLiteral" => Some((strlang::Lang::all(), true)),
            "string" => Some((strlang::Lang::all(), false)),
            "normalizedString" => Some((strlang::Lang::pattern("[^\t\n\r]*")?, false)),
            "token" => Some((strlang::Lang::pattern("([^ \t\n\r]+( [^ \t\n\r]+)*)?")?, false)),
            _ => None,
        },
        // Every other named type of the map has values, none of them a string.
        DRange::Named(_) => Some((none()?, true)),
        DRange::OneOf(values) => {
            let mut words: Vec<String> = Vec::new();
            let mut other = false;
            for value in values {
                match value {
                    Val::Str(word, None) => words.push(unescaped(word)),
                    Val::Opaque(_) => return None,
                    _ => other = true,
                }
            }
            let words: Vec<&str> = words.iter().map(String::as_str).collect();
            Some((strlang::Lang::words(&words)?, other))
        }
        // No string is a number, an IEEE value or a time instant. Whether
        // such a range has a value at all is not decided here; `true` is
        // read below only as "may have".
        DRange::Num(_) | DRange::Float(_) | DRange::Time(_) => Some((none()?, true)),
        DRange::Complement(inner) => {
            let (lang, _) = string_side(inner)?;
            // The complement of a range of the map always has a value
            // outside the untagged strings or is `rdfs:Literal`'s, which
            // has none: only the latter is decided as string-free.
            let other = !matches!(inner.as_ref(), DRange::Top);
            Some((strlang::Lang::combine(&[&lang], |inside| !inside[0])?, other))
        }
        DRange::Intersection(members) | DRange::Union(members) => {
            let all = matches!(d, DRange::Intersection(_));
            let sides: Option<Vec<_>> = members.iter().map(string_side).collect();
            let sides = sides?;
            let langs: Vec<&strlang::Lang> = sides.iter().map(|(lang, _)| lang.as_ref()).collect();
            let lang = strlang::Lang::combine(&langs, |inside| if all {
                inside.iter().all(|&inside| inside)
            } else {
                inside.iter().any(|&inside| inside)
            })?;
            let other = if all { sides.iter().all(|(_, other)| *other) } else { sides.iter().any(|(_, other)| *other) };
            Some((lang, other))
        }
        DRange::Unknown => None,
    }
}

/// `d1 ⊑ d2` when one of them is a string language.
fn lang_subsumed(d1: &DRange, d2: &DRange) -> Option<bool> {
    let disjoint_partition = |d: &DRange| matches!(d, DRange::Num(_) | DRange::Float(_) | DRange::Time(_));
    if disjoint_partition(d2) {
        // No string is a number, an IEEE value or a time instant.
        return match d1 { DRange::Lang(lang) => Some(lang.is_empty()), _ => None };
    }
    if disjoint_partition(d1) {
        return None; // below a language only when empty, which the caller's own tests decide
    }
    let (left, left_other) = string_side(d1)?;
    let (right, right_other) = string_side(d2)?;
    if left_other && !right_other {
        return Some(false);
    }
    if left_other {
        // Both reach outside the strings (`d2` is `rdfs:Literal` or
        // `rdf:PlainLiteral`, `d1` is not a language): not decided here.
        return None;
    }
    left.subset_of(&right)
}

/// `d1 ⊓ d2 = ∅` when one of them is a string language.
fn lang_disjoint(d1: &DRange, d2: &DRange) -> Option<bool> {
    if matches!(d1, DRange::Num(_) | DRange::Float(_) | DRange::Time(_))
        || matches!(d2, DRange::Num(_) | DRange::Float(_) | DRange::Time(_))
    {
        return Some(true);
    }
    let (left, _) = string_side(d1)?;
    let (right, _) = string_side(d2)?;
    // One of the two is a language, so a common value is a common string.
    left.disjoint_from(&right)
}

/// The two axes of a named type of the dateTime family.
fn named_time_range(datatype: &NamedDt) -> Option<time::TimeRange> {
    match datatype.kind {
        "dateTime" => Some(time::TimeRange::date_time()),
        "dateTimeStamp" => Some(time::TimeRange::stamp()),
        _ => None,
    }
}

/// The axes of a range of the dateTime family: a facet interval, a named
/// type, or `DataComplementOf(xsd:dateTimeStamp)` read inside an
/// intersection with another member of the family (the untimezoned values).
fn time_component(range: &DRange) -> Option<time::TimeRange> {
    match range {
        DRange::Time(range) => Some(range.clone()),
        DRange::Named(datatype) => named_time_range(datatype),
        DRange::Complement(inner) => match inner.as_ref() {
            DRange::Named(datatype) if datatype.kind == "dateTimeStamp" => Some(time::TimeRange::untimezoned()),
            _ => None,
        },
        _ => None,
    }
}

/// The axes of an atomic range of the dateTime family (no complement).
fn time_axes(range: &DRange) -> Option<time::TimeRange> {
    match range {
        DRange::Time(range) => Some(range.clone()),
        DRange::Named(datatype) => named_time_range(datatype),
        _ => None,
    }
}

/// Whether `lex` is in exclusive canonical XML form (RDF Concepts 5.1, the
/// lexical space of `rdf:XMLLiteral`), for the fragment this module decides:
/// character data and elements without attributes or namespace prefixes.
/// `Some(false)` when the form is decidedly not canonical: a raw `>` or
/// carriage return, a character or entity reference other than `&amp;`,
/// `&lt;`, `&gt;` and `&#xD;` (canonical XML writes the character), a CDATA
/// section, an empty-element tag, or white space inside a tag. `None` for
/// attributes, prefixed names, comments, processing instructions and
/// anything malformed. `lex` is the functional-syntax lexical form, whose
/// only escapes are `\"` and `\\`.
pub(crate) fn xml_canonical(lex: &str) -> Option<bool> {
    let mut text = String::with_capacity(lex.len());
    let mut chars = lex.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some(e @ ('\\' | '"')) => text.push(e),
                _ => return None,
            }
        } else {
            text.push(c);
        }
    }
    xml_canonical_text(&text)
}

/// [`xml_canonical`] on the unescaped lexical form.
pub(crate) fn xml_canonical_text(text: &str) -> Option<bool> {
    let bytes = text.as_bytes();
    let name_end = |from: usize| -> usize {
        let mut end = from;
        while end < bytes.len() && !matches!(bytes[end], b'>' | b'/' | b' ' | b'\t' | b'\n' | b'\r' | b'<' | b'&' | b'=') {
            end += 1;
        }
        end
    };
    let mut open: Vec<&str> = Vec::new();
    let mut verdict = true;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'>' | b'\r' => { verdict = false; i += 1; }
            b'&' => {
                let rest = &text[i..];
                let end = rest.find(';')?;
                if !matches!(&rest[..=end], "&amp;" | "&lt;" | "&gt;" | "&#xD;") {
                    verdict = false;
                }
                i += end + 1;
            }
            b'<' => {
                let rest = &text[i..];
                if rest.starts_with("<![CDATA[") {
                    verdict = false;
                    i += rest.find("]]>")? + 3;
                } else if rest.starts_with("<!") || rest.starts_with("<?") {
                    return None;
                } else if let Some(after) = rest.strip_prefix("</") {
                    let end = name_end(i + 2);
                    let name = &text[i + 2..end];
                    if open.pop()? != name {
                        return None;
                    }
                    if !after[name.len()..].starts_with('>') {
                        // `</a >` is well formed but not canonical.
                        let close = after.find('>')?;
                        if after[name.len()..close].trim_matches([' ', '\t', '\n', '\r']).is_empty() {
                            verdict = false;
                            i += 2 + close + 1;
                            continue;
                        }
                        return None;
                    }
                    i = end + 1;
                } else {
                    let end = name_end(i + 1);
                    let name = &text[i + 1..end];
                    if name.is_empty() || name.contains(':') || name.starts_with("xml") {
                        return None;
                    }
                    let tail = &text[end..];
                    if tail.starts_with('>') {
                        open.push(name);
                        i = end + 1;
                    } else if tail.starts_with("/>") {
                        verdict = false;
                        i = end + 2;
                    } else {
                        // White space inside the tag: attributes are
                        // outside the fragment; bare white space is not
                        // canonical.
                        let trimmed = tail.trim_start_matches([' ', '\t', '\n', '\r']);
                        if trimmed.starts_with('>') {
                            verdict = false;
                            open.push(name);
                            i = text.len() - trimmed.len() + 1;
                        } else if trimmed.starts_with("/>") {
                            verdict = false;
                            i = text.len() - trimmed.len() + 2;
                        } else {
                            return None;
                        }
                    }
                }
            }
            _ => i += 1,
        }
    }
    open.is_empty().then_some(verdict)
}

/// Decode an XSD 1.1 `hexBinary` lexical form (`([0-9a-fA-F]{2})*`) to octets.
fn parse_hex_binary(lex: &str) -> Option<Vec<u8>> {
    if lex.len() % 2 != 0 {
        return None;
    }
    let hex_val = |b: u8| -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    };
    let mut out = Vec::with_capacity(lex.len() / 2);
    for pair in lex.as_bytes().chunks_exact(2) {
        let hi = hex_val(pair[0])?;
        let lo = hex_val(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

/// Decode an XSD 1.1 section 3.3.16 `base64Binary` lexical form to octets.
/// Only single internal ASCII `#x20` spaces are permitted by the XSD 1.1
/// `Base64Binary` grammar (no leading/trailing spaces, no runs of spaces, no
/// tabs or newlines), and unused padding bits must be zero.
fn parse_base64_binary(lex: &str) -> Option<Vec<u8>> {
    if lex.is_empty() {
        return Some(Vec::new());
    }
    if lex.starts_with(' ') || lex.ends_with(' ') || lex.contains("  ") {
        return None;
    }
    let val = |b: u8| -> Option<u8> {
        match b {
            b'A'..=b'Z' => Some(b - b'A'),
            b'a'..=b'z' => Some(b - b'a' + 26),
            b'0'..=b'9' => Some(b - b'0' + 52),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    };
    let mut raw = Vec::with_capacity(lex.len());
    for b in lex.bytes() {
        if b == b' ' {
            continue;
        }
        if b == b'=' || val(b).is_some() {
            raw.push(b);
        } else {
            return None;
        }
    }
    if raw.len() % 4 != 0 {
        return None;
    }
    let padding = raw.iter().rev().take_while(|&&b| b == b'=').count();
    if padding > 2 {
        return None;
    }
    let content = &raw[..raw.len() - padding];
    if content.iter().any(|&b| val(b).is_none()) {
        return None;
    }
    match padding {
        0 => {}
        1 => {
            if val(*content.last()?)? & 3 != 0 {
                return None;
            }
        }
        2 => {
            if val(*content.last()?)? & 15 != 0 {
                return None;
            }
        }
        _ => return None,
    }
    let mut out = Vec::with_capacity((raw.len() / 4) * 3);
    for chunk in raw.chunks_exact(4) {
        let a = val(chunk[0])?;
        let b = val(chunk[1])?;
        out.push((a << 2) | (b >> 4));
        if chunk[2] != b'=' {
            let c = val(chunk[2])?;
            out.push((b << 4) | (c >> 2));
            if chunk[3] != b'=' {
                let d = val(chunk[3])?;
                out.push((c << 6) | d);
            }
        }
    }
    Some(out)
}

/// `v = w`? `None` when not comparable.
fn val_eq(v: &Val, w: &Val) -> Option<bool> {
    match (v, w) {
        (Val::Num(a), Val::Num(b)) => Some(a == b),
        (Val::Float32(a), Val::Float32(b)) => Some(a == b),
        (Val::Float64(a), Val::Float64(b)) => Some(a == b),
        (Val::DateTime(a), Val::DateTime(b)) => Some(a == b),
        (Val::Bool(a), Val::Bool(b)) => Some(a == b),
        (Val::Str(a, la), Val::Str(b, lb)) => Some(a == b && la == lb),
        (Val::Uri(a), Val::Uri(b)) => Some(a == b),
        (Val::Xml(a), Val::Xml(b)) => Some(a == b),
        (Val::HexBinary(a), Val::HexBinary(b)) => Some(a == b),
        (Val::Base64Binary(a), Val::Base64Binary(b)) => Some(a == b),
        // cross-partition values are always distinct
        (Val::Num(_), Val::Bool(_) | Val::Str(..))
        | (Val::Bool(_), Val::Num(_) | Val::Str(..))
        | (Val::Str(..), Val::Num(_) | Val::Bool(_)) => Some(false),
        (Val::Opaque(a), Val::Opaque(b)) if a == b => Some(true),
        _ => match (val_partition(v), val_partition(w)) {
            (Some(a), Some(b)) if a != b => Some(false),
            _ => None,
        },
    }
}

fn val_partition(v: &Val) -> Option<Partition> {
    match v {
        Val::Num(_) => Some(Partition::Numeric),
        Val::Float32(_) => Some(Partition::Float32),
        Val::Float64(_) => Some(Partition::Float64),
        Val::DateTime(_) => Some(Partition::Time),
        Val::Bool(_) => Some(Partition::Boolean),
        Val::Str(..) => Some(Partition::Strings),
        Val::Uri(_) => Some(Partition::Uri),
        Val::Xml(_) => Some(Partition::Other),
        Val::HexBinary(_) => Some(Partition::HexBinary),
        Val::Base64Binary(_) => Some(Partition::Base64Binary),
        Val::Opaque(_) => None,
    }
}

fn in_num_range(v: &Rat, r: &NumRange) -> Option<bool> {
    if r.integral && !v.is_integer() {
        return Some(false);
    }
    if r.base_kind == "decimal" && !v.is_decimal() {
        return Some(false);
    }
    if let Some((m, incl)) = &r.min {
        let ok = if *incl { m.le(v)? } else { m.lt(v)? };
        if !ok {
            return Some(false);
        }
    }
    if let Some((m, incl)) = &r.max {
        let ok = if *incl { v.le(m)? } else { v.lt(m)? };
        if !ok {
            return Some(false);
        }
    }
    Some(true)
}

/// `v ∈ D`?
fn val_in_range(v: &Val, d: &DRange) -> Option<bool> {
    match d {
        DRange::Union(members) => {
            let mut unknown = false;
            for member in members {
                match val_in_range(v, member) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => unknown = true,
                }
            }
            if unknown { None } else { Some(false) }
        }
        DRange::Intersection(members) => {
            let mut unknown = false;
            for member in members {
                match val_in_range(v, member) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => unknown = true,
                }
            }
            if unknown { None } else { Some(true) }
        }
        DRange::Float(r) => r.contains(v),
        DRange::Time(r) => match v {
            Val::DateTime(value) => r.contains(value),
            Val::Opaque(_) => None,
            _ => Some(false),
        },
        DRange::Top => Some(true),
        DRange::Unknown => None,
        DRange::Lang(lang) => match v {
            Val::Str(word, None) => Some(lang.contains(&unescaped(word))),
            Val::Opaque(_) => None,
            _ => Some(false),
        },
        DRange::Complement(inner) => val_in_range(v, inner).map(|member| !member),
        DRange::OneOf(vals) => {
            let mut any_unknown = false;
            for w in vals {
                match val_eq(v, w) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => any_unknown = true,
                }
            }
            if any_unknown {
                None
            } else {
                Some(false)
            }
        }
        DRange::Num(r) => match v {
            Val::Num(rv) => in_num_range(rv, r),
            Val::Bool(_)
            | Val::Str(..)
            | Val::Uri(_)
            | Val::Xml(_)
            | Val::HexBinary(_)
            | Val::Base64Binary(_)
            | Val::Float32(_)
            | Val::Float64(_)
            | Val::DateTime(_) => Some(false),
            Val::Opaque(_) => None,
        },
        DRange::Named(nd) => match v {
            Val::Float32(_) => Some(nd.part == Partition::Float32),
            Val::Float64(_) => Some(nd.part == Partition::Float64),
            Val::DateTime(value) => Some(nd.kind == "dateTime"
                || (nd.kind == "dateTimeStamp" && value.offset.is_some())),
            Val::Num(rv) => {
                if nd.part != Partition::Numeric {
                    return Some(false);
                }
                // `Val::Num` records the exact mathematical value but not a
                // proof that it is representable by IEEE binary32/binary64.
                // OWL 2 (Structural Specification, section 4.1) gives
                // xsd:float and xsd:double value spaces disjoint from
                // owl:real, and a `Val::Num` is always an owl:real value
                // (IEEE literals parse to `Float32`/`Float64`).
                if matches!(nd.kind, "float" | "double") {
                    return Some(false);
                }
                if nd.integral && !rv.is_integer() {
                    return Some(false);
                }
                if nd.kind == "decimal" && !rv.is_decimal() {
                    return Some(false);
                }
                if let Some(min) = nd.min {
                    if !Rat::from_int(min).le(rv)? {
                        return Some(false);
                    }
                }
                if let Some(max) = nd.max {
                    if !rv.le(&Rat::from_int(max))? {
                        return Some(false);
                    }
                }
                // a plain rational is a decimal/real value; float/double
                // value spaces contain only dyadic-representable values, so
                // membership there is unknown unless dyadic — keep it simple
                // and sound: report membership only for the decimal tower.
                Some(true)
            }
            Val::Bool(_) => Some(nd.part == Partition::Boolean),
            Val::Uri(_) => Some(nd.part == Partition::Uri),
            Val::Xml(_) => Some(nd.kind == "XMLLiteral"),
            Val::HexBinary(_) => Some(nd.part == Partition::HexBinary),
            Val::Base64Binary(_) => Some(nd.part == Partition::Base64Binary),
            Val::Str(s, lang) => {
                if nd.part != Partition::Strings {
                    return Some(false);
                }
                if nd.kind == "PlainLiteral" {
                    return Some(true);
                }
                // language-tagged literals are rdf:PlainLiteral values, not
                // xsd:string-family values
                if lang.is_some() {
                    return Some(false);
                }
                // membership below xsd:string is the value-space test of
                // the derived type
                derived_string_member(nd.kind, s)
            }
            Val::Opaque(_) => None,
        },
    }
}

/// `D1 ⊑ D2`?
fn range_subsumed(d1: &DRange, d2: &DRange) -> Option<bool> {
    // `¬¬x = x`.
    if let DRange::Complement(inner) = d1 {
        if let DRange::Complement(x) = inner.as_ref() { return range_subsumed(x, d2); }
    }
    if let DRange::Complement(inner) = d2 {
        if let DRange::Complement(x) = inner.as_ref() { return range_subsumed(d1, x); }
    }
    if let Some(a) = DecimalInterval::from_drange(d1) {
        if a.is_empty() == Some(true) {
            return Some(true);
        }
        if let Some(b) = DecimalInterval::from_drange(d2) {
            return a.subsumed(&b);
        }
    }
    if matches!(d1, DRange::Lang(_)) || matches!(d2, DRange::Lang(_)) {
        let structured = |d: &DRange| matches!(d, DRange::Union(_) | DRange::Intersection(_) | DRange::Complement(_));
        if !structured(d1) && !structured(d2) {
            return lang_subsumed(d1, d2);
        }
    }
    match (d1, d2) {
        (DRange::Float(a), _) if a.empty() => Some(true),
        (DRange::Time(a), _) if a.is_empty() => Some(true),
        (DRange::Float(a), DRange::Float(b)) => Some(a.subset(b)),
        (DRange::Float(a), DRange::Named(b)) => Some(a.part == b.part),
        (DRange::Named(a), DRange::Float(b)) => Some(
            matches!(a.part, Partition::Float32 | Partition::Float64)
                && FloatRange::full(a.part).subset(b)),
        (DRange::Float(_), DRange::Num(_)) => Some(false),
        (DRange::Num(_), DRange::Float(_)) => None,

        (_, DRange::Top) => Some(true),
        // A union is below `d2` iff every member is; a member decided
        // outside `d2` refutes it only when that member is non-empty, which
        // we do not track, so only the positive direction is decided.
        (DRange::Union(members), _) => {
            let mut all = true;
            for member in members {
                match range_subsumed(member, d2) {
                    Some(true) => {}
                    _ => all = false,
                }
            }
            all.then_some(true)
        }
        // `d1` is below a union when it is below one member (sufficient).
        (_, DRange::Union(members)) => members
            .iter()
            .any(|member| range_subsumed(d1, member) == Some(true))
            .then_some(true),
        // An intersection is below `d2` when one member is (sufficient);
        // `d1` is below an intersection iff it is below every member.
        (DRange::Intersection(members), _) => members
            .iter()
            .any(|member| range_subsumed(member, d2) == Some(true))
            .then_some(true),
        (_, DRange::Intersection(members)) => members
            .iter()
            .all(|member| range_subsumed(d1, member) == Some(true))
            .then_some(true),
        (DRange::Unknown, _) | (_, DRange::Unknown) => None,
        (DRange::OneOf(vals), _) => {
            // every enumerated value in d2
            let mut all = true;
            for v in vals {
                match val_in_range(v, d2) {
                    Some(true) => {}
                    Some(false) => return Some(false),
                    None => all = false,
                }
            }
            if all {
                Some(true)
            } else {
                None
            }
        }
        // subsumption INTO an enumeration: only decidable by enumerating the
        // left side, which the cover machinery handles separately — unknown
        (_, DRange::OneOf(_)) => None,
        // `¬a ⊑ ¬b` iff `b ⊑ a`; `x ⊑ ¬b` iff `x ∩ b = ∅`. (`¬a ⊑ x` needs
        // `a ∪ x` universal, which is decided by `extent`, not here.)
        (DRange::Complement(a), DRange::Complement(b)) =>
            (range_subsumed(b, a) == Some(true)).then_some(true),
        (_, DRange::Complement(b)) => (range_disjoint(d1, b) == Some(true)).then_some(true),
        (DRange::Complement(_), _) => None,
        // The dateTime family: axis-wise inclusion (exact on dense axes).
        // The free temporal types outside the map relate to nothing.
        (DRange::Time(a), other) => match time_axes(other) {
            Some(b) => Some(a.subset(&b)),
            None if matches!(other, DRange::Named(datatype) if datatype.part == Partition::Time) => None,
            None => Some(false),
        },
        (other, DRange::Time(b)) => match time_axes(other) {
            Some(a) => Some(a.subset(b)),
            None if matches!(other, DRange::Named(datatype) if datatype.part == Partition::Time) => None,
            None => match range_size(other) {
                Some(0) => Some(true),
                Some(_) => Some(false),
                None => None,
            },
        },
        (DRange::Named(a), DRange::Named(b)) => {
            if a.kind == b.kind { return Some(true); }
            if a.part != b.part {
                // distinct partitions are disjoint, so subsumption only for
                // empty ranges, which named types are not
                return Some(false);
            }
            match a.part {
                Partition::Numeric => {
                    if a.kind == b.kind {
                        return Some(true);
                    }
                    // IEEE float/double are not the unbounded mathematical
                    // real/decimal value space. Except for reflexivity above,
                    // leave cross-type inclusions unknown.
                    if matches!(a.kind, "float" | "double") || matches!(b.kind, "float" | "double")
                    {
                        return None;
                    }
                    if a.integral && b.integral {
                        let lo_ok = match (a.min, b.min) {
                            (_, None) => true,
                            (Some(am), Some(bm)) => am >= bm,
                            (None, Some(_)) => false,
                        };
                        let hi_ok = match (a.max, b.max) {
                            (_, None) => true,
                            (Some(am), Some(bm)) => am <= bm,
                            (None, Some(_)) => false,
                        };
                        return (lo_ok && hi_ok).then_some(true);
                    }
                    // OWL 2 numeric tower: every integer is a decimal, every
                    // decimal is rational, and every rational is real.
                    if a.integral && matches!(b.kind, "decimal" | "rational" | "real") {
                        return Some(true);
                    }
                    match (a.kind, b.kind) {
                        ("decimal", "rational" | "real") | ("rational", "real") => Some(true),
                        _ => None,
                    }
                }
                // The string family is a chain (XSD 1.1 part 2, sections
                // 3.3.1 and 3.4.1 to 3.4.7, with the XML name productions):
                // language ⊂ NCName ⊂ Name ⊂ NMTOKEN ⊂ token ⊂
                // normalizedString ⊂ string ⊂ rdf:PlainLiteral. A language
                // tag starts with a letter and has only letters, digits and
                // `-`, so it is an NCName; every NameStartChar is a
                // NameChar, so a Name is an NMTOKEN. Each difference is
                // infinite (`a:b`, `1a`, `a b`, ` a`, a tab, `"a"@en`).
                Partition::Strings => match (string_chain_rank(a.kind), string_chain_rank(b.kind)) {
                    (Some(x), Some(y)) => Some(x <= y),
                    _ => None,
                },
                // `xsd:dateTimeStamp` is `xsd:dateTime` with a required
                // timezone (OWL 2 section 4.7).
                Partition::Time if a.kind == "dateTimeStamp" && b.kind == "dateTime" => Some(true),
                _ => (a.kind == b.kind).then_some(true),
            }
        }
        (DRange::Num(_), DRange::Named(b)) => {
            // Numeric-tower pairs and empty `Num` ranges are already decided
            // by `DecimalInterval` above; any remaining named datatype lies in
            // a disjoint partition (including IEEE `float`/`double`).
            if b.part != Partition::Numeric {
                Some(false)
            } else {
                None
            }
        }
        (DRange::Named(a), DRange::Num(_)) => {
            if a.part != Partition::Numeric {
                Some(false)
            } else {
                None
            }
        }
        (DRange::Num(_), DRange::Num(_)) => None,
        (DRange::Top, _) => None,
        // A language next to a structured range: decided on the operands.
        (DRange::Lang(_), _) | (_, DRange::Lang(_)) => None,
    }
}

/// `D1 ∩ D2 = ∅`?
fn range_disjoint(d1: &DRange, d2: &DRange) -> Option<bool> {
    // `¬¬x = x`.
    if let DRange::Complement(inner) = d1 {
        if let DRange::Complement(x) = inner.as_ref() { return range_disjoint(x, d2); }
    }
    if let DRange::Complement(inner) = d2 {
        if let DRange::Complement(x) = inner.as_ref() { return range_disjoint(d1, x); }
    }
    if let Some(a) = DecimalInterval::from_drange(d1) {
        if a.is_empty() == Some(true) {
            return Some(true);
        }
        if let Some(b) = DecimalInterval::from_drange(d2) {
            return a.disjoint(&b);
        }
    }
    if let Some(b) = DecimalInterval::from_drange(d2) {
        if b.is_empty() == Some(true) {
            return Some(true);
        }
    }
    if matches!(d1, DRange::Lang(_)) || matches!(d2, DRange::Lang(_)) {
        let structured = |d: &DRange| matches!(d, DRange::Union(_) | DRange::Intersection(_) | DRange::Complement(_));
        if !structured(d1) && !structured(d2) {
            return lang_disjoint(d1, d2);
        }
    }
    match (d1, d2) {
        (DRange::Float(a), _) | (_, DRange::Float(a)) if a.empty() => Some(true),
        (DRange::Time(a), _) | (_, DRange::Time(a)) if a.is_empty() => Some(true),
        (DRange::Float(a), DRange::Float(b)) => Some(a.disjoint(b)),
        (DRange::Float(a), DRange::Named(b)) | (DRange::Named(b), DRange::Float(a)) =>
            Some(a.part != b.part),
        (DRange::Float(_), DRange::Num(_)) | (DRange::Num(_), DRange::Float(_)) => Some(true),

        (DRange::Union(members), other) | (other, DRange::Union(members)) => {
            let mut all = true;
            for member in members {
                match range_disjoint(member, other) {
                    Some(true) => {}
                    Some(false) => return Some(false),
                    None => all = false,
                }
            }
            all.then_some(true)
        }
        // An intersection is disjoint from `other` when one member is.
        (DRange::Intersection(members), other) | (other, DRange::Intersection(members)) => members
            .iter()
            .any(|member| range_disjoint(member, other) == Some(true))
            .then_some(true),
        (DRange::Unknown, _) | (_, DRange::Unknown) => None,
        (DRange::Top, _) | (_, DRange::Top) => Some(false), // named ranges are non-empty
        (DRange::OneOf(vals), other) | (other, DRange::OneOf(vals)) => {
            let mut all_out = true;
            for v in vals {
                match val_in_range(v, other) {
                    Some(true) => return Some(false),
                    Some(false) => {}
                    None => all_out = false,
                }
            }
            if all_out {
                Some(true)
            } else {
                None
            }
        }
        // `¬a ∩ x = ∅` iff `x ⊑ a`. (`¬a ∩ ¬b = ∅` needs `a ∪ b` universal.)
        (DRange::Complement(_), DRange::Complement(_)) => None,
        (DRange::Complement(a), other) | (other, DRange::Complement(a)) =>
            (range_subsumed(other, a) == Some(true)).then_some(true),
        (DRange::Time(a), other) | (other, DRange::Time(a)) => match time_axes(other) {
            Some(b) => Some(a.disjoint(&b)),
            None if matches!(other, DRange::Named(datatype) if datatype.part == Partition::Time) => None,
            None => Some(true),
        },
        (DRange::Named(a), DRange::Named(b)) => {
            if a.part != b.part {
                return Some(true);
            }
            match a.part {
                Partition::Numeric => {
                    // disjoint iff the integer bounds separate
                    match (a.max, b.min) {
                        (Some(amax), Some(bmin)) if amax < bmin => return Some(true),
                        _ => {}
                    }
                    match (b.max, a.min) {
                        (Some(bmax), Some(amin)) if bmax < amin => return Some(true),
                        _ => {}
                    }
                    Some(false) // numeric named types always share values otherwise (0 or overlap)
                }
                _ => Some(false),
            }
        }
        (DRange::Num(_), DRange::Named(b)) | (DRange::Named(b), DRange::Num(_)) => {
            // Numeric-tower pairs and empty `Num` ranges are already decided
            // by `DecimalInterval` above.
            if b.part != Partition::Numeric {
                Some(true)
            } else {
                None
            }
        }
        (DRange::Num(_), DRange::Num(_)) => None,
        // A language next to a structured range: decided on the operands.
        (DRange::Lang(_), _) | (_, DRange::Lang(_)) => None,
    }
}

/// Enumerate a finite range up to `cap` values (for the covering clause).
/// Every synthesized literal is verified to parse back as a decided non-opaque
/// value; if any literal fails to round-trip, returns `None` so callers fail closed.
fn enumerate_range(d: &DRange, cap: usize) -> Option<Vec<String>> {
    let vals = enumerate_range_raw(d, cap)?;
    for lit in &vals {
        let name = format!("__dt__val__{lit}");
        if !synthesized_name_valid(&name) {
            return None;
        }
    }
    Some(vals)
}

fn enumerate_range_raw(d: &DRange, cap: usize) -> Option<Vec<String>> {
    match d {
        DRange::Float(r) if r.empty() => Some(vec![]),
        // A finite IEEE interval: its values in rank order (+0 and -0 are
        // two values), as literals that parse back to the same bits.
        DRange::Float(r) if !r.nan && r.hi - r.lo < cap as u64 => {
            let datatype = if r.part == Partition::Float32 { "float" } else { "double" };
            Some((r.lo..=r.hi).map(|rank| {
                let bits = FloatRange::unrank(rank, r.part);
                let text = if r.part == Partition::Float32 {
                    ieee_lexical(f32::from_bits(bits as u32) as f64, f32::from_bits(bits as u32).to_string(),
                        format!("{:e}", f32::from_bits(bits as u32)))
                } else {
                    ieee_lexical(f64::from_bits(bits), f64::from_bits(bits).to_string(),
                        format!("{:e}", f64::from_bits(bits)))
                };
                format!("\"{text}\"^^xsd:{datatype}")
            }).collect())
        }
        // A bounded named integer datatype (`xsd:byte`, `unsignedShort`, …).
        DRange::Named(nd) if nd.integral && nd.min.is_some() && nd.max.is_some() => {
            let (lo, hi) = (nd.min?, nd.max?);
            if hi < lo {
                return Some(vec![]);
            }
            if hi.abs_diff(lo).saturating_add(1) > cap as u128 {
                return None;
            }
            Some((lo..=hi).map(|v| format!("\"{}\"^^xsd:integer", v)).collect())
        }
        DRange::OneOf(_) => None, // handled via the serialized literals directly
        DRange::Named(nd) if nd.finite_bool => Some(vec![
            "\"true\"^^xsd:boolean".to_string(),
            "\"false\"^^xsd:boolean".to_string(),
        ]),
        DRange::Num(r) if r.integral => {
            let (min, mincl) = r.min.as_ref()?;
            let (max, maxcl) = r.max.as_ref()?;
            match min.cmp_exact(max) {
                std::cmp::Ordering::Greater => return Some(vec![]),
                std::cmp::Ordering::Equal if !(*mincl && *maxcl && min.is_integer()) => {
                    return Some(vec![]);
                }
                _ => {}
            }
            // smallest integer ≥ min (respecting exclusivity)
            let mut lo = div_ceil_rat(min)?;
            if !mincl && Rat::from_int(lo) == *min {
                lo = lo.checked_add(1)?;
            }
            let mut hi = div_floor_rat(max)?;
            if !maxcl && Rat::from_int(hi) == *max {
                hi = hi.checked_sub(1)?;
            }
            if lo > hi {
                return Some(vec![]);
            }
            let n = hi.abs_diff(lo).saturating_add(1);
            if n > cap as u128 {
                return None;
            }
            Some(
                (lo..=hi)
                    .map(|v| format!("\"{}\"^^xsd:integer", v))
                    .collect(),
            )
        }
        // An empty dense interval (`R ⊑ ⊥`) or a dense single-point interval (`R ⊑ {v}`).
        DRange::Num(_) if range_size(d) == Some(0) => Some(vec![]),
        DRange::Num(r) if range_size(d) == Some(1) => {
            let (Some((lo, true)), Some((hi, true))) = (&r.min, &r.max) else { return None };
            (lo == hi).then(|| vec![vocabulary::numeric_literal(lo)])
        }
        // An empty dateTime interval, or one untimezoned value.
        DRange::Time(r) if r.is_empty() => Some(vec![]),
        DRange::Time(r) => r.single_value().map(|lexical| vec![format!("\"{lexical}\"^^xsd:dateTime")]),
        DRange::Lang(lang) => lang.enumerate(cap)?.iter().map(|word| string_literal(word)).collect(),
        _ => None,
    }
}

/// The string a lexical form denotes: `Val::Str` keeps the form as the
/// functional syntax spells it, with `\"` and `\\` escaped.
fn unescaped(lexical: &str) -> String {
    let mut out = String::with_capacity(lexical.len());
    let mut chars = lexical.chars();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' { chars.next().unwrap_or(c) } else { c });
    }
    out
}

/// The value of the untagged string `word`.
fn string_value(word: &str) -> Val {
    Val::Str(word.replace('\\', "\\\\").replace('"', "\\\""), None)
}

/// The plain literal token of the string `word`.
fn string_literal(word: &str) -> Option<String> {
    let token = format!("\"{}\"", word.replace('\\', "\\\\").replace('"', "\\\""));
    matches!(parse_literal(&token), Some((Val::Str(parsed, None), _)) if unescaped(&parsed) == word).then_some(token)
}

/// Lexical form of a finite or infinite IEEE value in the `xsd:float` /
/// `xsd:double` lexical space (`INF`, `-INF`; the exponent form otherwise).
fn ieee_lexical(value: f64, _display: String, exponent: String) -> String {
    if value == f64::INFINITY {
        "INF".to_string()
    } else if value == f64::NEG_INFINITY {
        "-INF".to_string()
    } else {
        exponent
    }
}

/// Number of values of a range: `Some(n)` when it is finite with a known
/// size, `Some(u128::MAX)` when it is infinite, `None` when the oracle
/// cannot tell (unknown datatypes, string facets, opaque structure).
fn range_size(d: &DRange) -> Option<u128> {
    match d {
        DRange::Top => Some(u128::MAX),
        DRange::Named(nd) if nd.finite_bool => Some(2),
        DRange::Named(nd) if nd.integral => match (nd.min, nd.max) {
            (Some(lo), Some(hi)) => Some(if hi < lo { 0 } else { hi.abs_diff(lo).saturating_add(1) }),
            _ => Some(u128::MAX),
        },
        // The remaining named types of the map are infinite or (float,
        // double) larger than any count a source can state.
        DRange::Named(_) => Some(u128::MAX),
        DRange::Num(r) if r.integral => {
            let (Some((min, mincl)), Some((max, maxcl))) = (&r.min, &r.max) else {
                return Some(u128::MAX);
            };
            match min.cmp_exact(max) {
                std::cmp::Ordering::Greater => return Some(0),
                std::cmp::Ordering::Equal if !(*mincl && *maxcl && min.is_integer()) => {
                    return Some(0);
                }
                _ => {}
            }
            let mut lo = div_ceil_rat(min)?;
            if !mincl && Rat::from_int(lo) == *min { lo = lo.checked_add(1)?; }
            let mut hi = div_floor_rat(max)?;
            if !maxcl && Rat::from_int(hi) == *max { hi = hi.checked_sub(1)?; }
            Some(if lo > hi { 0 } else { hi.abs_diff(lo).saturating_add(1) })
        }
        // A dense interval is infinite unless it is a point or empty.
        DRange::Num(r) => match (&r.min, &r.max) {
            (Some((lo, lo_in)), Some((hi, hi_in))) => {
                if lo == hi {
                    Some(if *lo_in && *hi_in && (r.base_kind != "decimal" || lo.is_decimal()) {
                        1
                    } else {
                        0
                    })
                } else if hi.lt(lo)? {
                    Some(0)
                } else {
                    Some(u128::MAX)
                }
            }
            _ => Some(u128::MAX),
        },
        DRange::Time(r) => Some(r.size()),
        DRange::Lang(lang) => lang.size(),
        DRange::Float(r) => Some(if r.empty() { 0 } else {
            (r.hi.saturating_sub(r.lo) as u128 + 1) + u128::from(r.nan)
        }),
        // Distinct values only (`"1"^^xsd:integer` and `"1.0"^^xsd:decimal`
        // are one value); an opaque member leaves the size undecided.
        DRange::OneOf(values) => {
            let keys: Option<BTreeSet<String>> = values.iter().map(value_key).collect();
            keys.map(|keys| keys.len() as u128)
        }
        // The complement of `rdfs:Literal` is empty; the complement of any
        // other atomic range contains a whole other partition of the map
        // (infinite). A complement of a Boolean combination is decided
        // through its finite values only.
        DRange::Complement(inner) => match inner.as_ref() {
            DRange::Top => Some(0),
            DRange::Named(_)
            | DRange::Num(_)
            | DRange::Float(_)
            | DRange::Time(_)
            | DRange::Lang(_)
            | DRange::OneOf(_) => Some(u128::MAX),
            _ => None,
        },
        // Exact: an infinite member makes the union infinite; finite members
        // are enumerated and counted by identity (members may overlap).
        DRange::Union(members) => {
            let sizes: Option<Vec<u128>> = members.iter().map(range_size).collect();
            let sizes = sizes?;
            if sizes.iter().any(|&size| size == u128::MAX) {
                return Some(u128::MAX);
            }
            finite_value_keys(d, MAX_ENUMERATED_SIZE).map(|keys| keys.len() as u128)
        }
        DRange::Intersection(members) => finite_value_keys(d, MAX_ENUMERATED_SIZE)
            .map(|keys| keys.len() as u128)
            .or_else(|| dense_band(members).then_some(u128::MAX)),
        DRange::Unknown => None,
    }
}

/// `A ⊓ ¬B` for an infinite decimal-tower range `A` that is not integral
/// and an unbounded named type `B` of a lower value kind (integers below
/// decimals below rationals below reals): the band cells of
/// `vocabulary::decimal_cells`. Every nonempty open interval has infinitely
/// many values of each kind that are not of a lower kind, so it is infinite.
fn dense_band(members: &[DRange]) -> bool {
    let level = |kind: &str, integral: bool| -> u8 {
        if integral { 0 } else { match kind { "rational" => 2, "real" => 3, _ => 1 } }
    };
    let [outer, DRange::Complement(inner)] = members else { return false };
    let outer_level = match outer {
        DRange::Num(range) if !range.integral => level(range.base_kind, false),
        DRange::Named(datatype) if datatype.part == Partition::Numeric && !datatype.integral => level(datatype.kind, false),
        _ => return false,
    };
    let DRange::Named(lower) = inner.as_ref() else { return false };
    lower.part == Partition::Numeric && lower.min.is_none() && lower.max.is_none()
        && level(lower.kind, lower.integral) < outer_level
        && range_size(outer) == Some(u128::MAX)
}

/// Upper bound on the values enumerated to decide the size of a Boolean
/// combination of ranges.
const MAX_ENUMERATED_SIZE: usize = 4096;

/// The values of a finite range, enumerated exactly: the enumeration of an
/// atomic range (`enumerate_range`, or the members of a `DataOneOf`), the
/// union of its members' values, or the values of one finite member of an
/// intersection that the whole intersection decidedly contains. `None` when
/// the range is not decided finite within `cap` values.
fn finite_values(d: &DRange, cap: usize) -> Option<Vec<Val>> {
    match d {
        DRange::OneOf(values) => (values.len() <= cap).then(|| values.clone()),
        DRange::Union(members) => {
            let mut out: Vec<Val> = Vec::new();
            for member in members {
                out.extend(finite_values(member, cap)?);
                if out.len() > cap {
                    return None;
                }
            }
            Some(out)
        }
        DRange::Intersection(members) => {
            let base = members.iter().find_map(|member| finite_values(member, cap))?;
            let mut out = Vec::new();
            for value in base {
                if val_in_range(&value, d)? {
                    out.push(value);
                }
            }
            Some(out)
        }
        DRange::Complement(inner) if matches!(inner.as_ref(), DRange::Top) => Some(Vec::new()),
        _ => enumerate_range(d, cap)?.iter()
            .map(|literal| parse_literal(literal).map(|(value, _)| value))
            .collect(),
    }
}

/// The identity keys of the values of a finite range (`finite_values`).
fn finite_value_keys(d: &DRange, cap: usize) -> Option<BTreeSet<String>> {
    finite_values(d, cap)?.iter().map(value_key).collect()
}

/// Membership of a glued literal in the data range named `range` (a
/// `__dt__` concept), when decided.
pub(crate) fn literal_in_range(literal: &str, range: &str) -> Option<bool> {
    let (value, _) = parse_literal(literal)?;
    if matches!(value, Val::Opaque(_)) {
        return None;
    }
    match classify_name(range)? {
        DtEntry::Range(_, range) => val_in_range(&value, &range),
        DtEntry::Value(_, other) => val_eq(&value, &other),
    }
}

/// Identity key of a glued literal (see `value_key`): two literals with a
/// key denote one data value exactly when their keys are equal.
pub(crate) fn literal_identity_key(literal: &str) -> Option<String> {
    value_key(&parse_literal(literal)?.0)
}

/// `heads` are exactly the values of the finite IEEE interval, bounded
/// integer datatype, or finite string language `range`, as `enumerate_range`
/// lists them for a counted cover: the cover clause `range → ⋁ heads` is then
/// exact.
pub(crate) fn exact_enumerated_cover(range: &str, heads: &[&str]) -> bool {
    let Some(DtEntry::Range(_, parsed)) = classify_name(range) else { return false };
    if !matches!(parsed, DRange::Float(_) | DRange::Named(_) | DRange::Lang(_)) {
        return false;
    }
    let Some(values) = enumerate_range(&parsed, heads.len()) else { return false };
    let keys = |names: &mut dyn Iterator<Item = String>| -> Option<BTreeSet<String>> {
        names.map(|name| match classify_name(&name)? {
            DtEntry::Value(_, value) => value_key(&value),
            DtEntry::Range(..) => None,
        }).collect()
    };
    let expected = keys(&mut values.into_iter().map(|literal| format!("__dt__val__{literal}")));
    let present = keys(&mut heads.iter().map(|name| name.to_string()));
    expected.is_some() && expected == present
}

/// Exact value-space size of the intersection of built-in OWL 2 data ranges
/// given in resolved canonical functional syntax (e.g.
/// `<http://www.w3.org/2001/XMLSchema#string>`,
/// `DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#string> ...)`).
/// Returns `Some(u128::MAX)` when infinite, `Some(n)` when finite with exact
/// size `n`, and `None` whenever the intersection size is undecided (fail
/// closed).
pub(crate) fn exact_builtin_ranges_intersection_size(resolved_ranges: &[String]) -> Option<u128> {
    if resolved_ranges.is_empty() {
        return Some(u128::MAX);
    }
    let expr = if resolved_ranges.len() == 1 {
        resolved_ranges[0].clone()
    } else {
        format!("DataIntersectionOf({})", resolved_ranges.join(" "))
    };
    let parsed = parse_complex(&expr);
    if matches!(parsed, DRange::Unknown) {
        return None;
    }
    range_size(&parsed)
}

/// The number of values of the data range named `name` (a `__dt__` range
/// concept), when the oracle decides it; `u128::MAX` for an infinite range.
pub(crate) fn data_range_size(name: &str) -> Option<u128> {
    match classify_name(name)? {
        DtEntry::Range(_, range) => range_size(&range),
        DtEntry::Value(..) => Some(1),
    }
}

/// Finite upper bound on the number of values in `d` (never returns
/// `u128::MAX`). Used only for provably sound cardinality simplifications
/// (`≥n p.F ≡ ⊥` when `n > bound`, `≤n p.F ≡ ⊤` when `n >= bound`).
fn drange_upper_bound(d: &DRange) -> Option<u128> {
    if let Some(size) = range_size(d).filter(|&s| s != u128::MAX) {
        return Some(size);
    }
    match d {
        DRange::Union(members) => {
            let mut sum: u128 = 0;
            for m in members {
                let bound = drange_upper_bound(m)?;
                sum = sum.checked_add(bound)?;
                if sum == u128::MAX {
                    return None;
                }
            }
            Some(sum)
        }
        DRange::Intersection(members) => {
            let mut best: Option<u128> = None;
            let mut dec: Option<DecimalInterval> = None;
            for (i, m) in members.iter().enumerate() {
                if let Some(b) = drange_upper_bound(m) {
                    best = Some(best.map_or(b, |prev| prev.min(b)));
                }
                if let Some(iv) = DecimalInterval::from_drange(m) {
                    dec = match dec {
                        None => Some(iv),
                        Some(prev) => prev.intersect(&iv),
                    };
                }
                for other in &members[i + 1..] {
                    if range_disjoint(m, other) == Some(true) {
                        return Some(0);
                    }
                }
            }
            if let Some(iv) = dec {
                if let Some(b) = iv.finite_size() {
                    best = Some(best.map_or(b, |prev| prev.min(b)));
                }
            }
            best
        }
        _ => None,
    }
}

/// Finite upper bound on the cardinality of the intersection of the given
/// `__dt__...` data-range or value concepts (never returns `u128::MAX`).
/// Unrecognized or infinite conjuncts are safely ignored because intersecting
/// with any set can only shrink cardinality.
pub(crate) fn data_range_intersection_upper_bound(names: &[&str]) -> Option<u128> {
    let mut best: Option<u128> = None;
    let mut dec: Option<DecimalInterval> = None;
    let mut ranges: Vec<DRange> = Vec::new();
    for &name in names {
        let Some(entry) = classify_name(name) else {
            continue;
        };
        match entry {
            DtEntry::Value(..) => {
                best = Some(best.map_or(1, |prev| prev.min(1)));
            }
            DtEntry::Range(_, range) => {
                if let Some(b) = drange_upper_bound(&range) {
                    best = Some(best.map_or(b, |prev| prev.min(b)));
                }
                if let Some(iv) = DecimalInterval::from_drange(&range) {
                    dec = match dec {
                        None => Some(iv),
                        Some(prev) => prev.intersect(&iv),
                    };
                }
                ranges.push(range);
            }
        }
    }
    if let Some(iv) = dec {
        if let Some(b) = iv.finite_size() {
            best = Some(best.map_or(b, |prev| prev.min(b)));
        }
    }
    if best != Some(0) && ranges.len() >= 2 && ranges.len() <= 32 {
        for i in 0..ranges.len() {
            for j in (i + 1)..ranges.len() {
                if range_disjoint(&ranges[i], &ranges[j]) == Some(true) {
                    return Some(0);
                }
            }
        }
    }
    best
}

/// The ranges of `names` that a data count up to `bound` can exhaust but
/// that the relation clauses cannot cover with `cover_cap` enumerated
/// values: a finite range larger than the cap and at most `bound`, or a
/// range of unknown size. With none of them, every finite range a count of
/// at most `bound` can exhaust has its exact cover (docs/DATATYPES.md,
/// "Counting over data values").
pub fn ranges_beyond_cover(names: &BTreeSet<String>, cover_cap: usize, bound: u64) -> Vec<String> {
    if bound < 2 {
        return Vec::new();
    }
    names.iter().filter_map(|name| match classify_name(name)? {
        DtEntry::Range(_, range) => match range_size(&range) {
            None => Some(name.clone()),
            Some(size) if size > cover_cap as u128 && size <= bound as u128 => {
                matches!(range, DRange::OneOf(_)).then_some(()).map_or(Some(name.clone()), |_| None)
            }
            Some(_) => None,
        },
        DtEntry::Value(..) => None,
    }).collect()
}

/// Collect every literal value mentioned inside a data range (`DataOneOf`,
/// including when nested inside unions, intersections, or complements).
fn collect_range_values<'a>(range: &'a DRange, out: &mut Vec<&'a Val>) {
    match range {
        DRange::OneOf(vals) => out.extend(vals.iter()),
        DRange::Union(members) | DRange::Intersection(members) => {
            for member in members {
                collect_range_values(member, out);
            }
        }
        DRange::Complement(inner) => collect_range_values(inner, out),
        _ => {}
    }
}

/// Deduplicate vocabulary values by exact OWL 2 value identity (or raw
/// opaque token) so distinct lexical spellings of one value count once.
fn dedup_values<'a>(raw: Vec<&'a Val>) -> Vec<&'a Val> {
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();
    let mut seen_opaque: BTreeSet<&'a str> = BTreeSet::new();
    let mut unique = Vec::with_capacity(raw.len());
    for v in raw {
        match value_key(v) {
            Some(key) => {
                if seen_keys.insert(key) {
                    unique.push(v);
                }
            }
            None => match v {
                Val::Opaque(tok) => {
                    if seen_opaque.insert(tok.as_str()) {
                        unique.push(v);
                    }
                }
                _ => unique.push(v),
            },
        }
    }
    unique
}

/// The finite ranges of `names` (with their sizes) that the values of the
/// vocabulary together with the count bound can exhaust:
/// `|R| ≤ |V ∩ R| + max(bound, 1)`, where `V` includes both standalone value
/// concepts (`DataHasValue`, assertions, point cells) and literal values inside
/// `DataOneOf` (directly or inside Boolean combinations), deduplicated by
/// value identity, and `V ∩ R` counts every value whose membership in `R` is
/// not decided false. Such a range needs its exact cover: without it a node
/// labelled `R` and excluded from each of its values satisfies the clauses but
/// has no value (`range_exhaust.ofn`, finding 2 of docs/DATATYPES.md "Lean
/// coverage"). `DataOneOf` ranges are skipped here because `range_cover`
/// always emits their exact cover regardless of `cover_cap`. Ranges of unknown
/// size are left to `ranges_beyond_cover`.
pub fn exhaustible_ranges(names: &BTreeSet<String>, bound: u64) -> Vec<(String, u128)> {
    let entries: Vec<DtEntry> = names.iter().filter_map(|n| classify_name(n)).collect();
    let mut raw_values: Vec<&Val> = Vec::new();
    for e in &entries {
        match e {
            DtEntry::Value(_, v) => raw_values.push(v),
            DtEntry::Range(_, r) => collect_range_values(r, &mut raw_values),
        }
    }
    let values = dedup_values(raw_values);
    let reach = u128::from(bound.max(1));
    entries.iter().filter_map(|e| match e {
        DtEntry::Range(name, range) => {
            if matches!(range, DRange::OneOf(_)) {
                return None;
            }
            let size = range_size(range)?;
            if size == u128::MAX {
                return None;
            }
            let inside = values.iter().filter(|v| val_in_range(v, range) != Some(false)).count() as u128;
            (size <= inside.saturating_add(reach)).then(|| (name.clone(), size))
        }
        DtEntry::Value(..) => None,
    }).collect()
}

/// Does the relation encoding emit an exact cover of the range `name` with
/// the enumeration cap `cap` (`range_cover`)?
pub fn range_has_cover(name: &str, cap: usize) -> bool {
    match classify_name(name) {
        Some(DtEntry::Range(n, r)) => range_cover(&n, &r, cap).is_some(),
        _ => false,
    }
}

fn div_ceil_rat(r: &Rat) -> Option<i128> {
    let q = r.num.div_euclid(r.den);
    if r.num.rem_euclid(r.den) == 0 {
        Some(q)
    } else {
        q.checked_add(1)
    }
}
fn div_floor_rat(r: &Rat) -> Option<i128> {
    Some(r.num.div_euclid(r.den))
}

/// A `__dt__` concept occurring in the clause set, classified.
enum DtEntry {
    Range(String, DRange),
    Value(String, Val),
}

fn classify_name(name: &str) -> Option<DtEntry> {
    if is_value_aux_name(name) {
        return None;
    }
    let rest = name.strip_prefix("__dt__")?;
    if let Some(lit) = rest.strip_prefix("val__") {
        if lit == "opaque" {
            return None;
        }
        let (v, _) = parse_literal(lit)?;
        return Some(DtEntry::Value(name.to_string(), v));
    }
    if let Some(text) = rest.strip_prefix("c__") {
        return Some(DtEntry::Range(name.to_string(), parse_complex(text)));
    }
    if rest == "opaque" || rest == "val" {
        return None;
    }
    Some(DtEntry::Range(
        name.to_string(),
        range_of_internal_name(rest),
    ))
}

/// Atomic datatype symbols for which the native completion bridge has a
/// complete model in its deliberately narrow `Exists`/`Forall` data fragment.
/// This is not a claim that the whole datatype module is complete. The bridge
/// separately checks source-axiom shape, role-local ranges, cardinalities, and
/// that every generated relation clause is encoded.
pub(crate) fn bridge_exact_atomic_family(name: &str) -> Option<&'static str> {
    if is_value_aux_name(name) {
        return None;
    }
    let Some(rest) = name.strip_prefix("__dt__") else {
        return None;
    };
    if let Some(literal) = rest.strip_prefix("val__") {
        let Some((value, datatype)) = parse_literal(literal) else {
            return None;
        };
        let builtin = datatype.as_deref().and_then(builtin_datatype_key);
        return match (value, builtin) {
            (Val::Bool(_), Some("boolean")) => Some("boolean"),
            // Integral decimal spellings denote the same values as integer
            // literals. Keep the exact lexical/value check; fractional decimal
            // values remain outside this atomic bridge admission boundary.
            (Val::Num(value), Some("decimal" | "integer" | "int" | "nonNegativeInteger" | "positiveInteger"))
                if value.is_integer() && exact_swrl_integer(literal).is_some() => Some("integer"),
            (Val::Str(_, None), Some("string")) => Some("string"),
            (Val::Str(_, None), None) if datatype.is_none() => Some("string"),
            (Val::Float32(_), Some("float")) => Some("float"),
            (Val::DateTime(_), Some("dateTime")) => Some("dateTime"),
            _ => None,
        };
    }
    if let Some(text) = rest.strip_prefix("c__") {
        // `DataOneOf(false,true)` is extensionally exactly xsd:boolean, not
        // merely a finite subset of it.  Treat either source ordering as the
        // atomic boolean family so the bridge can consume OWL ontologies that
        // spell a data-property range as the explicit two-value enumeration.
        // Every other complex range remains fail-closed.
        let DRange::OneOf(values) = parse_complex(text) else {
            return None;
        };
        if values.len() == 2
            && values.iter().any(|value| matches!(value, Val::Bool(false)))
            && values.iter().any(|value| matches!(value, Val::Bool(true)))
        {
            return Some("boolean");
        }
        return bridge_exact_finite_values(name).map(|_| "finite");
    }
    if matches!(rest, "opaque" | "val") {
        return None;
    }
    match range_of_internal_name(rest) {
        DRange::Named(datatype)
            if matches!(
                datatype.kind,
                "boolean"
                    | "dateTime"
                    | "decimal"
                    | "int"
                    | "integer"
                    | "nonNegativeInteger"
                    | "positiveInteger"
                    | "string"
                    | "float"
            ) =>
        {
            Some(match datatype.kind {
                // Keep the exact range identity in `range_of_internal_name`;
                // this return value is only the disjoint value-space family.
                // The bridge uses `bridge_exact_atomic_subsumed` below for
                // direction-sensitive range checks.
                "decimal" | "int" | "integer" | "nonNegativeInteger" | "positiveInteger" => {
                    "decimal"
                }
                other => other,
            })
        }
        _ => None,
    }
}

/// Explicit finite ranges whose literals all have validated exact values.
/// The bridge must additionally verify an exhaustive cover in its own input.
pub(crate) fn bridge_exact_finite_values(name: &str) -> Option<Vec<String>> {
    let text = name.strip_prefix("__dt__c__")?;
    let mut parser = Parser::new(text);
    let Node::List("DataOneOf", args) = parser.parse().ok()? else { return None };
    let literals = glued_atoms(&args)?;
    if literals.is_empty() { return None; }
    literals.into_iter().map(|literal| {
        let name = format!("__dt__val__{literal}");
        bridge_exact_atomic_name(&name).then_some(name)
    }).collect()
}

/// `true` when `range` is an admitted integral decimal-tower range and every
/// integer it contains lies in one of the admitted integral ranges or integer
/// values named in `head` (the frontend's finite-difference cover).
pub(crate) fn bridge_exact_integral_cover(range: &str, head: &[&str]) -> bool {
    if !bridge_tbox_atomic_name(range) || range.starts_with("__dt__val__") {
        return false;
    }
    let Some(DtEntry::Range(_, outer)) = classify_name(range) else { return false };
    let Some(outer) = integral_interval(&outer) else { return false };
    let mut parts = Vec::new();
    for name in head {
        if !bridge_tbox_atomic_name(name) {
            return false;
        }
        match classify_name(name) {
            Some(DtEntry::Range(_, inner)) => match integral_interval(&inner) {
                Some(interval) => parts.push(interval),
                None => return false,
            },
            Some(DtEntry::Value(_, Val::Num(value))) if value.is_integer() =>
                parts.push((Some(value.num), Some(value.num))),
            _ => return false,
        }
    }
    integral_difference(outer, &parts, 0).is_some_and(|missing| missing.is_empty())
}

/// Bridge-TBox variant of [`bridge_exact_finite_values`]: the enumerated
/// literals may be any value of the bridge-TBox map (e.g. xsd:double,
/// xsd:decimal, xsd:anyURI). The narrow function stays unchanged for the data
/// ABox projection.
pub(crate) fn bridge_tbox_finite_values(name: &str) -> Option<Vec<String>> {
    let text = name.strip_prefix("__dt__c__")?;
    let mut parser = Parser::new(text);
    let Node::List("DataOneOf", args) = parser.parse().ok()? else { return None };
    let literals = glued_atoms(&args)?;
    if literals.is_empty() { return None; }
    literals.into_iter().map(|literal| {
        let name = format!("__dt__val__{literal}");
        bridge_tbox_atomic_name(&name).then_some(name)
    }).collect()
}

/// Bridge-TBox variant of [`bridge_exact_finite_cover`].
pub(crate) fn bridge_tbox_finite_cover(range: &str, head: &[&str]) -> bool {
    let Some(values) = bridge_tbox_finite_values(range) else { return false };
    let mut parsed_values = Vec::with_capacity(values.len());
    for value in &values {
        let Some(parsed) = ParsedBridgeValue::of(value) else { return false };
        parsed_values.push(parsed);
    }
    let mut parsed_head = Vec::with_capacity(head.len());
    for value in head {
        let Some(parsed) = ParsedBridgeValue::of(value) else { return false };
        parsed_head.push(parsed);
    }
    parsed_values.iter().all(|value| parsed_head.iter().any(|other|
        value.equal(other) == Some(true)))
        && parsed_head.iter().all(|value| parsed_values.iter().any(|other|
            value.equal(other) == Some(true)))
}

/// Compare a finite range with a proposed value-concept cover extensionally.
/// Lexical aliases can repeat a value, but cannot omit or add a value.
pub(crate) fn bridge_exact_finite_cover(range: &str, head: &[&str]) -> bool {
    let Some(values) = bridge_exact_finite_values(range) else { return false };
    let mut parsed_values = Vec::with_capacity(values.len());
    for value in &values {
        let Some(parsed) = ParsedBridgeValue::of(value) else { return false };
        parsed_values.push(parsed);
    }
    let mut parsed_head = Vec::with_capacity(head.len());
    for value in head {
        let Some(parsed) = ParsedBridgeValue::of(value) else { return false };
        parsed_head.push(parsed);
    }
    parsed_values.iter().all(|value| parsed_head.iter().any(|other|
        value.equal(other) == Some(true)))
        && parsed_head.iter().all(|value| parsed_values.iter().any(|other|
            value.equal(other) == Some(true)))
}

/// `true` when `range` is an IEEE range of the bridge map and the IEEE
/// ranges and values named in `heads` cover exactly its values: every head
/// lies inside `range` and every rank of `range` (and its `NaN`) lies in
/// some head. This is the cell cover `R → c₁ ∨ … ∨ cₖ` of
/// `vocabulary::ieee_cells`.
pub(crate) fn bridge_exact_ieee_cell_cover(range: &str, heads: &[&str]) -> bool {
    let Some(outer) = bridge_ieee_interval(range) else { return false };
    let mut pieces: Vec<(u64, u64)> = Vec::new();
    let mut nan = false;
    for head in heads {
        if let Some(inner) = bridge_ieee_interval(head) {
            if inner.part != outer.part || !inner.subset(&outer) {
                return false;
            }
            nan |= inner.nan;
            if inner.lo <= inner.hi {
                pieces.push((inner.lo, inner.hi));
            }
            continue;
        }
        let Some(DtEntry::Value(_, value)) = classify_name(head) else { return false };
        let Some((bits, is_nan)) = outer.value_bits(&value) else { return false };
        if outer.contains(&value) != Some(true) {
            return false;
        }
        if is_nan {
            nan = true;
        } else {
            let rank = FloatRange::rank(bits, outer.part);
            pieces.push((rank, rank));
        }
    }
    if outer.nan && !nan {
        return false;
    }
    if outer.lo > outer.hi {
        return true;
    }
    pieces.sort_unstable();
    let mut next = outer.lo;
    for (lo, hi) in pieces {
        if lo > next {
            return false;
        }
        if hi >= next {
            if hi == u64::MAX {
                return true;
            }
            next = hi + 1;
        }
        if next > outer.hi {
            return true;
        }
    }
    next > outer.hi
}

pub(crate) fn bridge_exact_atomic_name(name: &str) -> bool {
    bridge_exact_atomic_family(name).is_some()
}

/// `true` for a literal whose lexical form is in the xsd:decimal lexical
/// space `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)` (no exponent, no padding).
fn exact_decimal_lexical(literal: &str) -> bool {
    let Some(close) = literal.rfind('"') else { return false };
    if !literal.starts_with('"') || close == 0 {
        return false;
    }
    let lex = &literal[1..close];
    let digits = lex.strip_prefix(['+', '-']).unwrap_or(lex);
    let (whole, fraction) = match digits.split_once('.') {
        Some((whole, fraction)) => (whole, Some(fraction)),
        None => (digits, None),
    };
    let all_digits = |text: &str| text.bytes().all(|byte| byte.is_ascii_digit());
    all_digits(whole) && fraction.is_none_or(all_digits)
        && (!whole.is_empty() || fraction.is_some_and(|fraction| !fraction.is_empty()))
}

/// `true` for a literal whose lexical form is in the `owl:rational` lexical
/// space `(\+|-)?[0-9]+/[0-9]*[1-9][0-9]*` (no spaces, no denominator sign).
fn exact_rational_lexical(literal: &str) -> bool {
    let Some(close) = literal.rfind('"') else { return false };
    if !literal.starts_with('"') || close == 0 {
        return false;
    }
    parse_rational_fraction(&literal[1..close]).is_some()
}

/// Bridge-TBox extension of [`bridge_exact_atomic_family`]. It is consumed
/// only by the native completion bridge's TBox datatype certificate
/// (`konclude_ht::bridge`), which additionally checks relation-clause
/// evidence, body sensitivity, and exact IEEE cell sizes for the members
/// added here. The data-ABox projection and tableau callers keep the narrower
/// map. The additional members are:
///
/// * `xsd:anyURI` as a named range. OWL 2 (Structural Specification,
///   section 4.6) gives it the set of all IRIs as value space, disjoint from
///   `xsd:string` and from every other datatype of the map except
///   `rdfs:Literal`. Its literal values remain opaque and are not admitted.
/// * `xsd:double` as a named range and its literal values, parsed at binary64
///   width (XSD 1.1 round-half-to-even lexical mapping) and compared by
///   identity: `+0` and `-0` are distinct, `NaN` is one value equal to itself.
/// * Facet intervals `minInclusive/minExclusive/maxInclusive/maxExclusive`
///   over `xsd:double` or `xsd:float` with same-width facet values. Facets
///   compare by IEEE equality (both zeros satisfy a zero bound) and exclude
///   `NaN` (OWL 2 section 4.2, XSD 1.1 section 3.3.4).
/// * `rdfs:Literal`, the top data range ("any set of data values that
///   contains the union of the value spaces of all datatypes").
/// `true` for the exact fresh opaque literal `"v"^^<...>` registered by
/// `orchestrate::data_properties::extension` for `--data-properties` in THIS run.
pub(crate) fn is_data_property_probe_value(name: &str) -> bool {
    let Some(datatype_iri) = name
        .strip_prefix("__dt__val__\"v\"^^<")
        .and_then(|rest| rest.strip_suffix('>'))
    else {
        return false;
    };
    super::synthetic::is_data_probe_datatype(datatype_iri)
}

pub(crate) fn bridge_tbox_atomic_family(name: &str) -> Option<&'static str> {
    if is_value_aux_name(name) {
        return None;
    }
    if is_data_property_probe_value(name) {
        return Some("dataproperty_probe");
    }
    if let Some(family) = bridge_exact_atomic_family(name) {
        return Some(family);
    }
    let rest = name.strip_prefix("__dt__")?;
    if let Some(literal) = rest.strip_prefix("val__") {
        let (value, datatype) = parse_literal(literal)?;
        return match (value, datatype.as_deref().and_then(builtin_datatype_key)) {
            (Val::Float64(_), Some("double")) => Some("double"),
            (Val::Uri(_), Some("anyURI")) => Some("anyURI"),
            (Val::Xml(_), Some("XMLLiteral")) => Some("XMLLiteral"),
            (Val::HexBinary(_), Some("hexBinary")) => Some("hexBinary"),
            (Val::Base64Binary(_), Some("base64Binary")) => Some("base64Binary"),
            (Val::DateTime(_), Some("dateTimeStamp")) => Some("dateTime"),
            // Bounded/signed/unsigned integer-subtype literals whose lexical
            // form and value bounds pass `exact_swrl_integer` (mirrors the
            // integer branch in `bridge_exact_atomic_family`).
            (
                Val::Num(value),
                Some(
                    "long" | "short" | "byte" | "nonPositiveInteger" | "negativeInteger"
                        | "unsignedLong" | "unsignedInt" | "unsignedShort" | "unsignedByte",
                ),
            ) if value.is_integer() && exact_swrl_integer(literal).is_some() => Some("integer"),
            // Language-tagged literals (`"s"@lang` and `"s@lang"^^rdf:PlainLiteral`)
            // lie in `rdf:PlainLiteral` outside `xsd:string`; untagged
            // `"s@"^^rdf:PlainLiteral` denotes the `xsd:string` value `s`.
            (Val::Str(_, Some(lang)), None) if datatype.is_none() && !lang.is_empty() => {
                Some("langString")
            }
            (Val::Str(_, Some(lang)), Some("rdf:PlainLiteral")) if !lang.is_empty() => {
                Some("langString")
            }
            (Val::Str(_, None), Some("rdf:PlainLiteral")) => Some("string"),
            // xsd:decimal values are exact rationals; the decimal lexical space
            // has no exponent (XSD 1.1 decimalLexicalRep), so require it.
            (Val::Num(_), Some("decimal")) if exact_decimal_lexical(literal) => Some("decimal"),
            // owl:rational values are exact rationals in numerator/denominator form.
            (Val::Num(_), Some("rational")) if exact_rational_lexical(literal) => Some("decimal"),
            _ => None,
        };
    }
    if let Some(text) = rest.strip_prefix("c__") {
        return match parse_complex(text) {
            DRange::Float(range) if range.part == Partition::Float32 => Some("float"),
            DRange::Float(range) if range.part == Partition::Float64 => Some("double"),
            // Facet intervals over the numeric tower (real, rational, decimal
            // or an integer datatype base). Their realizability is certified by
            // `bridge_decimal_cells_realizable`.
            DRange::Num(_) => Some("decimal"),
            // Dense band cells of the decimal tower (`I ⊓ ¬K_below` emitted by
            // `vocabulary::decimal_cells`, e.g. `owl:real(-1,1) ⊓ ¬integer`).
            DRange::Intersection(members) if dense_band(&members) => Some("decimal"),
            // Regular string languages (`DatatypeRestriction(xsd:string ...)`
            // with length/pattern facets and the exact cells emitted by
            // `vocabulary::string_cells`). Their realizability is certified by
            // `bridge_string_cells_realizable` / `string_cells_exact`.
            DRange::Lang(_) => Some("string"),
            // A union of named datatypes from the exact map. Its semantics
            // reaches the bridge through the member inclusions and the union
            // cover clause, both checked by the bridge.
            DRange::OneOf(_) => bridge_tbox_finite_values(name).map(|_| "finite"),
            DRange::Union(_) => union_member_names(name)
                .filter(|members| members.iter().all(|member| {
                    !member.starts_with("__dt__c__") && bridge_tbox_atomic_name(member)
                }))
                .map(|_| "union"),
            // The complement of a named range or facet interval of the map
            // (not of `rdfs:Literal`, `xsd:anyURI`, an enumeration or a
            // Boolean range). The bridge checks its excluded middle and
            // disjointness clauses, treats the operand as body-sensitive in
            // the cell certificates, and realizes a node without any range
            // of a family by a fresh IRI (`bridge_exact_complement_operand`).
            DRange::Complement(_) => bridge_exact_complement_operand(name).map(|_| "complement"),
            _ => None,
        };
    }
    if matches!(rest, "opaque" | "val") {
        return None;
    }
    match range_of_internal_name(rest) {
        DRange::Top => Some("literal"),
        DRange::Named(datatype) if datatype.kind == "anyURI" => Some("anyURI"),
        DRange::Named(datatype) if datatype.kind == "XMLLiteral" => Some("XMLLiteral"),
        DRange::Named(datatype) if datatype.kind == "double" => Some("double"),
        // Binary datatypes (OWL 2 §4.5): infinite value spaces, pairwise
        // disjoint from each other and from every other datatype family.
        // Their literals stay outside the exact map (fail closed).
        DRange::Named(datatype) if datatype.kind == "hexBinary" => Some("hexBinary"),
        DRange::Named(datatype) if datatype.kind == "base64Binary" => Some("base64Binary"),
        // `xsd:dateTimeStamp` ⊂ `xsd:dateTime` (OWL 2 §4.7): both infinite with
        // an infinite untimezoned difference and decided literal membership.
        DRange::Named(datatype) if datatype.kind == "dateTimeStamp" => Some("dateTime"),
        // XSD derived string chain below `xsd:string`: `language ⊂ NCName ⊂
        // Name ⊂ NMTOKEN ⊂ token ⊂ normalizedString ⊂ string`, where every
        // step difference is infinite and pairwise subsumption is decided.
        // (`rdf:PlainLiteral` remains outside this map as tested; non-ASCII
        // literal membership stays undecided and fails closed in
        // `tbox_extension_evidence_exact`.)
        DRange::Named(datatype)
            if datatype.part == Partition::Strings
                && datatype.kind != "PlainLiteral"
                && string_chain_rank(datatype.kind).is_some() =>
        {
            Some("string")
        }
        // Every bounded/unbounded numeric-tower datatype of the map (`real`,
        // `rational`, `long`, `short`, `unsignedInt`, `negativeInteger`, ...):
        // decided by `bridge_decimal_cells_realizable`.
        DRange::Named(datatype)
            if datatype.part == Partition::Numeric
                && (datatype.integral || matches!(datatype.kind, "real" | "rational")) =>
        {
            Some("decimal")
        }
        _ => None,
    }
}

/// The operand of an admitted complement range (see
/// `bridge_tbox_atomic_family`): a named range or facet interval of the
/// decimal, IEEE, string, boolean, dateTime or XMLLiteral family.
pub(crate) fn bridge_exact_complement_operand(name: &str) -> Option<String> {
    let operand = complement_operand_name(name)?;
    if operand.starts_with("__dt__val__") {
        return None;
    }
    if let Some(text) = operand.strip_prefix("__dt__c__") {
        if !matches!(parse_complex(text), DRange::Num(_) | DRange::Float(_)) {
            return None;
        }
    }
    matches!(bridge_tbox_atomic_family(&operand),
        Some("decimal" | "float" | "double" | "string" | "boolean" | "dateTime" | "XMLLiteral"
            | "hexBinary" | "base64Binary"))
        .then_some(operand)
}

pub(crate) fn bridge_tbox_atomic_name(name: &str) -> bool {
    bridge_tbox_atomic_family(name).is_some()
}

/// `true` for an admitted IEEE facet interval (`__dt__c__DatatypeRestriction`
/// over float/double), as opposed to a named range or a literal value.
pub(crate) fn bridge_ieee_facet_range(name: &str) -> bool {
    name.strip_prefix("__dt__c__")
        .is_some_and(|text| matches!(parse_complex(text), DRange::Float(_)))
}

/// `true` for an admitted facet interval of any width or base: IEEE
/// (float/double) or decimal tower.
pub(crate) fn bridge_facet_range(name: &str) -> bool {
    bridge_tbox_atomic_name(name)
        && name.strip_prefix("__dt__c__")
            .is_some_and(|text| matches!(parse_complex(text), DRange::Float(_) | DRange::Num(_)))
}

/// `true` for an admitted named or facet decimal-tower range.
pub(crate) fn bridge_decimal_range(name: &str) -> bool {
    !name.starts_with("__dt__val__")
        && bridge_tbox_atomic_family(name) == Some("decimal")
        && DecimalInterval::of(name).is_some()
}

/// `true` for an admitted named or facet IEEE range (not a literal value).
pub(crate) fn bridge_ieee_range(name: &str) -> bool {
    if name.starts_with("__dt__val__") {
        return false;
    }
    matches!(bridge_tbox_atomic_family(name), Some("float" | "double"))
        && bridge_ieee_interval(name).is_some()
}

fn bridge_ieee_interval(name: &str) -> Option<FloatRange> {
    match bridge_exact_atomic_range(name)? {
        DRange::Float(range) => Some(range),
        DRange::Named(datatype) if matches!(datatype.part, Partition::Float32 | Partition::Float64) =>
            Some(FloatRange::full(datatype.part)),
        _ => None,
    }
}

/// Bitmask of the four disjoint value strata of the OWL 2 decimal tower:
/// - bit 0 (`0b0001`): integers (`Z`)
/// - bit 1 (`0b0010`): non-integer terminating decimals (`D \ Z`)
/// - bit 2 (`0b0100`): non-decimal rationals (`Q \ D`)
/// - bit 3 (`0b1000`): irrational reals (`R \ Q`)
const STRATUM_INT: u8 = 1 << 0;
const STRATUM_DEC: u8 = 1 << 1;
const STRATUM_RAT: u8 = 1 << 2;
const STRATUM_IRR: u8 = 1 << 3;
const STRATA_DENSE: u8 = STRATUM_DEC | STRATUM_RAT | STRATUM_IRR;

fn rat_stratum(value: &Rat) -> u8 {
    if value.is_integer() {
        STRATUM_INT
    } else if value.is_decimal() {
        STRATUM_DEC
    } else {
        STRATUM_RAT
    }
}

fn tower_level_of(integral: bool, kind: &str) -> u8 {
    if integral {
        0
    } else {
        match kind {
            "decimal" => 1,
            "rational" => 2,
            "real" => 3,
            _ => 1,
        }
    }
}

fn strata_through(level: u8) -> u8 {
    (1u8 << (level + 1)) - 1
}

/// An admitted numeric-tower range or dense band as an interval of `owl:real`
/// intersected with a non-empty subset of the four decimal-tower strata.
#[derive(Clone, Debug, PartialEq, Eq)]
struct DecimalInterval {
    strata: u8,
    lo: Option<(Rat, bool)>,
    hi: Option<(Rat, bool)>,
}

impl DecimalInterval {
    fn from_drange(range: &DRange) -> Option<Self> {
        match range {
            DRange::Named(datatype)
                if datatype.part == Partition::Numeric
                    && !matches!(datatype.kind, "float" | "double") =>
            {
                let level = tower_level_of(datatype.integral, datatype.kind);
                Some(Self {
                    strata: strata_through(level),
                    lo: datatype.min.map(|bound| (Rat::from_int(bound), true)),
                    hi: datatype.max.map(|bound| (Rat::from_int(bound), true)),
                })
            }
            DRange::Num(range) => {
                let level = tower_level_of(range.integral, range.base_kind);
                Some(Self {
                    strata: strata_through(level),
                    lo: range.min,
                    hi: range.max,
                })
            }
            DRange::Intersection(members) if dense_band(members) => {
                let [outer, DRange::Complement(inner)] = members.as_slice() else { return None };
                let mut interval = Self::from_drange(outer)?;
                let DRange::Named(lower) = inner.as_ref() else { return None };
                let lower_level = tower_level_of(lower.integral, lower.kind);
                interval.strata &= !strata_through(lower_level);
                (interval.strata != 0).then_some(interval)
            }
            _ => None,
        }
    }

    fn of(name: &str) -> Option<Self> {
        Self::from_drange(&bridge_exact_atomic_range(name)?)
    }

    /// Interval membership of a rational value, ignoring strata.
    fn spans(&self, value: &Rat) -> Option<bool> {
        if let Some((bound, inclusive)) = &self.lo {
            if !(if *inclusive { bound.le(value)? } else { bound.lt(value)? }) {
                return Some(false);
            }
        }
        if let Some((bound, inclusive)) = &self.hi {
            if !(if *inclusive { value.le(bound)? } else { value.lt(bound)? }) {
                return Some(false);
            }
        }
        Some(true)
    }

    /// Whether the nonempty open gap `(lo, hi)` between consecutive cuts lies
    /// inside `self`'s interval bounds (ignoring strata). Caller guarantees no
    /// endpoint of `self` lies strictly inside `(lo, hi)`.
    fn spans_open_gap(&self, lo: Option<&Rat>, hi: Option<&Rat>) -> Option<bool> {
        if let Some((bound, _)) = &self.lo {
            match lo {
                Some(l) if bound.le(l)? => {}
                _ => return Some(false),
            }
        }
        if let Some((bound, _)) = &self.hi {
            match hi {
                Some(h) if h.le(bound)? => {}
                _ => return Some(false),
            }
        }
        Some(true)
    }

    fn contains(&self, value: &Rat) -> Option<bool> {
        Some((self.strata & rat_stratum(value) != 0) && self.spans(value)?)
    }

    fn intersect(&self, other: &Self) -> Option<Self> {
        let lo = match (&self.lo, &other.lo) {
            (None, b) => *b,
            (a, None) => *a,
            (Some((a, ai)), Some((b, bi))) => match rat_cmp(a, b)? {
                std::cmp::Ordering::Less => Some((*b, *bi)),
                std::cmp::Ordering::Greater => Some((*a, *ai)),
                std::cmp::Ordering::Equal => Some((*a, *ai && *bi)),
            },
        };
        let hi = match (&self.hi, &other.hi) {
            (None, b) => *b,
            (a, None) => *a,
            (Some((a, ai)), Some((b, bi))) => match rat_cmp(a, b)? {
                std::cmp::Ordering::Less => Some((*a, *ai)),
                std::cmp::Ordering::Greater => Some((*b, *bi)),
                std::cmp::Ordering::Equal => Some((*a, *ai && *bi)),
            },
        };
        Some(Self {
            strata: self.strata & other.strata,
            lo,
            hi,
        })
    }

    fn is_empty(&self) -> Option<bool> {
        if self.strata == 0 {
            return Some(true);
        }
        if let (Some((lo, li)), Some((hi, hi_inc))) = (&self.lo, &self.hi) {
            match rat_cmp(lo, hi)? {
                std::cmp::Ordering::Greater => return Some(true),
                std::cmp::Ordering::Equal => {
                    return Some(!(*li && *hi_inc && (self.strata & rat_stratum(lo) != 0)));
                }
                std::cmp::Ordering::Less => {}
            }
        }
        if self.strata & STRATA_DENSE != 0 {
            return Some(false);
        }
        if self.lo.is_none() || self.hi.is_none() {
            return Some(false);
        }
        let lo_int = match &self.lo {
            None => None,
            Some((bound, inclusive)) => {
                let floor = div_floor_rat(bound)?;
                Some(if bound.is_integer() && *inclusive { floor } else { floor.checked_add(1)? })
            }
        };
        let hi_int = match &self.hi {
            None => None,
            Some((bound, inclusive)) => {
                let floor = div_floor_rat(bound)?;
                Some(if bound.is_integer() && !inclusive { floor.checked_sub(1)? } else { floor })
            }
        };
        Some(matches!((lo_int, hi_int), (Some(lo), Some(hi)) if hi < lo))
    }

    fn finite_size(&self) -> Option<u128> {
        if self.is_empty() == Some(true) {
            return Some(0);
        }
        if self.strata & STRATA_DENSE != 0 {
            if let (Some((lo, li)), Some((hi, hi_inc))) = (&self.lo, &self.hi) {
                if rat_cmp(lo, hi) == Some(std::cmp::Ordering::Equal) {
                    return Some(if *li && *hi_inc && (self.strata & rat_stratum(lo) != 0) {
                        1
                    } else {
                        0
                    });
                }
            }
            return None;
        }
        let (lo_b, lo_inc) = self.lo?;
        let (hi_b, hi_inc) = self.hi?;
        let lo_floor = div_floor_rat(&lo_b)?;
        let lo_int = if lo_b.is_integer() && lo_inc {
            lo_floor
        } else {
            lo_floor.checked_add(1)?
        };
        let hi_floor = div_floor_rat(&hi_b)?;
        let hi_int = if hi_b.is_integer() && !hi_inc {
            hi_floor.checked_sub(1)?
        } else {
            hi_floor
        };
        if hi_int < lo_int {
            Some(0)
        } else {
            let count = hi_int.abs_diff(lo_int).saturating_add(1);
            (count < u128::MAX).then_some(count)
        }
    }

    fn disjoint(&self, other: &Self) -> Option<bool> {
        self.intersect(other)?.is_empty()
    }

    fn subsumed(&self, other: &Self) -> Option<bool> {
        let extra_strata = Self {
            strata: self.strata & !other.strata,
            lo: self.lo,
            hi: self.hi,
        };
        if !extra_strata.is_empty()? {
            return Some(false);
        }
        let common = self.strata & other.strata;
        if let Some((bound, inclusive)) = other.lo {
            let below = Self {
                strata: common,
                lo: None,
                hi: Some((bound, !inclusive)),
            };
            if !self.intersect(&below)?.is_empty()? {
                return Some(false);
            }
        }
        if let Some((bound, inclusive)) = other.hi {
            let above = Self {
                strata: common,
                lo: Some((bound, !inclusive)),
                hi: None,
            };
            if !self.intersect(&above)?.is_empty()? {
                return Some(false);
            }
        }
        Some(true)
    }
}

fn rat_cmp(left: &Rat, right: &Rat) -> Option<std::cmp::Ordering> {
    Some(left.cmp_exact(right))
}

/// Number of integers strictly between `lo` and `hi` (`None` bound is
/// unbounded); saturates at `u128::MAX`.
fn integers_strictly_between(lo: Option<&Rat>, hi: Option<&Rat>) -> Option<u128> {
    let (Some(lo), Some(hi)) = (lo, hi) else { return Some(u128::MAX) };
    let first = if lo.is_integer() { lo.num.checked_add(1)? } else { div_floor_rat(lo)?.checked_add(1)? };
    let last = if hi.is_integer() { hi.num.checked_sub(1)? } else { div_floor_rat(hi)? };
    Some(if last < first { 0 } else { last.abs_diff(first).saturating_add(1) })
}

/// Number of values of `interval` (saturating; `u128::MAX` = infinite) and
/// how many of them are among `values`.
fn decimal_interval_capacity(interval: &DecimalInterval, values: &[Rat]) -> Option<(u128, u128)> {
    let occupied = values.iter().map(|value| interval.contains(value)).collect::<Option<Vec<bool>>>()?
        .into_iter().filter(|&inside| inside).count() as u128;
    if interval.is_empty()? {
        return Some((0, 0));
    }
    let size: u128 = if interval.strata == 0 {
        0
    } else if interval.strata == STRATUM_INT {
        if interval.lo.is_none() || interval.hi.is_none() {
            u128::MAX
        } else {
            let lo = match &interval.lo {
                None => None,
                Some((bound, inclusive)) => {
                    let floor = div_floor_rat(bound)?;
                    Some(if bound.is_integer() && *inclusive { floor } else { floor.checked_add(1)? })
                }
            };
            let hi = match &interval.hi {
                None => None,
                Some((bound, inclusive)) => {
                    let floor = div_floor_rat(bound)?;
                    Some(if bound.is_integer() && !inclusive { floor.checked_sub(1)? } else { floor })
                }
            };
            match (lo, hi) {
                (Some(lo), Some(hi)) if hi < lo => 0,
                (Some(lo), Some(hi)) => hi.abs_diff(lo).saturating_add(1),
                _ => u128::MAX,
            }
        }
    } else {
        match (&interval.lo, &interval.hi) {
            (Some((lo, li)), Some((hi, hi_inc))) => match rat_cmp(lo, hi)? {
                std::cmp::Ordering::Greater => 0,
                std::cmp::Ordering::Equal => {
                    u128::from(*li && *hi_inc && (interval.strata & rat_stratum(lo) != 0))
                }
                std::cmp::Ordering::Less => u128::MAX,
            },
            _ => u128::MAX,
        }
    };
    Some((size, occupied))
}

/// Values of the decimal-tower range `name` that are not among `literals`
/// (saturating; `u128::MAX` = infinite). `None` when undecided.
pub(crate) fn bridge_decimal_free_capacity(name: &str, literals: &[&str]) -> Option<u128> {
    let interval = DecimalInterval::of(name)?;
    let mut values: Vec<Rat> = Vec::new();
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else { continue };
        match parse_literal(token) {
            Some((Val::Num(value), _)) => if !values.contains(&value) { values.push(value) },
            Some((Val::Opaque(_), datatype))
                if datatype.as_deref().and_then(builtin_datatype_key).and_then(named_dt_kind)
                    .is_some_and(|d| d.part == Partition::Numeric) => return None,
            _ => {}
        }
    }
    let (size, occupied) = decimal_interval_capacity(&interval, &values)?;
    Some(if size == u128::MAX { u128::MAX } else { size.saturating_sub(occupied) })
}

/// Fast exact path of [`bridge_decimal_cells_realizable`] for a cell-covered
/// vocabulary. A member is *atomic* when the present clauses relate it to
/// every other member by inclusion or disjointness. When every non-atomic
/// member has a present cover whose heads are all atomic, every admissible
/// label contains an atomic `C` and then equals the inclusion closure of `C`
/// (any other member is disjoint from `C`). Such a label is realized exactly
/// by the values of `C`, so it suffices that each atomic member holds
/// `required` values outside `literals`. `None` = not applicable.
fn decimal_cells_by_atoms(
    ranges: &[&str],
    intervals: &[DecimalInterval],
    inclusion: &dyn Fn(usize, usize) -> bool,
    disjoint: &dyn Fn(usize, usize) -> bool,
    literals: &[&str],
    required: u128,
    covers: &[(usize, Vec<usize>)],
) -> Option<bool> {
    let k = ranges.len();
    let atomic: Vec<bool> = (0..k)
        .map(|i| (0..k).all(|j| i == j || inclusion(i, j) || disjoint(i, j)))
        .collect();
    let covered = (0..k).all(|i| atomic[i] || covers.iter().any(|(body, heads)|
        *body == i && !heads.is_empty() && heads.iter().all(|&head| atomic[head])));
    if !covered {
        return None;
    }
    let mut values: Vec<Rat> = Vec::new();
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else { continue };
        match parse_literal(token) {
            Some((Val::Num(value), _)) => if !values.contains(&value) { values.push(value) },
            Some((Val::Opaque(_), _)) => return None,
            _ => {}
        }
    }
    for (index, interval) in intervals.iter().enumerate() {
        if !atomic[index] {
            continue;
        }
        let (size, occupied) = decimal_interval_capacity(interval, &values)?;
        let free = if size == u128::MAX { u128::MAX } else { size.saturating_sub(occupied) };
        if free < required {
            if std::env::var_os("KM_BRIDGE_PROGRESS").is_some() {
                eprintln!("BRIDGE-DECIMAL-CELL: atomic={} size={size} occupied={occupied} required={required}", ranges[index]);
            }
            return Some(false);
        }
    }
    Some(true)
}

/// Exact cell certificate for the decimal-tower ranges (`decimal`, the
/// admitted integer datatypes, and decimal/integer facet intervals); the
/// counterpart of [`bridge_ieee_cells_realizable`] with the same obligation:
/// every label set `S` closed under the present inclusions and free of
/// present disjoint pairs needs two values that lie in every range of `S`,
/// in no body-sensitive range outside `S`, and that are no present literal.
///
/// Values are counted exactly over the decimal line cut at every range
/// endpoint: an open piece holds infinitely many decimals (or the exact
/// number of integers when a member of `S` is integral); an endpoint piece
/// holds one value. For example, with `nonNegativeInteger` and a
/// body-sensitive `positiveInteger`, the label `{nonNegativeInteger}` is
/// realized only by `0`, so two forced-distinct successors fail the
/// certificate.
pub(crate) fn bridge_decimal_cells_realizable(
    ranges: &[&str],
    body_sensitive: &[bool],
    inclusion: &dyn Fn(usize, usize) -> bool,
    disjoint: &dyn Fn(usize, usize) -> bool,
    literals: &[&str],
    required: u128,
    covers: &[(usize, Vec<usize>)],
) -> Option<bool> {
    if ranges.is_empty() {
        return Some(true);
    }
    if body_sensitive.len() != ranges.len() {
        return None;
    }
    let intervals: Vec<DecimalInterval> =
        ranges.iter().map(|name| DecimalInterval::of(name)).collect::<Option<_>>()?;
    if let Some(decided) = decimal_cells_by_atoms(ranges, &intervals, inclusion, disjoint, literals, required, covers) {
        return Some(decided);
    }
    if ranges.len() > 20 {
        return None;
    }
    let mut values: Vec<Rat> = Vec::new();
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else { continue };
        match parse_literal(token) {
            Some((Val::Num(value), _)) => values.push(value),
            Some((Val::Opaque(_), datatype))
                if datatype.as_deref().and_then(builtin_datatype_key)
                    .and_then(named_dt_kind).is_some_and(|d| d.part == Partition::Numeric
                        && !matches!(d.kind, "float" | "double")) => return None,
            _ => {}
        }
    }
    let mut unique: Vec<Rat> = Vec::new();
    for value in values {
        if !unique.contains(&value) {
            unique.push(value);
        }
    }
    let values = unique;
    // Cut points: every finite endpoint, sorted and deduplicated.
    let mut cuts: Vec<Rat> = Vec::new();
    for interval in &intervals {
        for (bound, _) in interval.lo.iter().chain(interval.hi.iter()) {
            cuts.push(*bound);
        }
    }
    let mut failed = false;
    cuts.sort_by(|a, b| rat_cmp(a, b).unwrap_or_else(|| { failed = true; std::cmp::Ordering::Equal }));
    if failed {
        return None;
    }
    cuts.dedup();
    enum Piece { Open(Option<Rat>, Option<Rat>), Point(Rat) }
    let mut pieces: Vec<Piece> = Vec::new();
    let mut previous: Option<Rat> = None;
    for cut in &cuts {
        pieces.push(Piece::Open(previous, Some(*cut)));
        pieces.push(Piece::Point(*cut));
        previous = Some(*cut);
    }
    pieces.push(Piece::Open(previous, None));
    let k = ranges.len();
    // Per piece: interval membership vector and bounds.
    struct Cell { spans: u32, point: Option<Rat>, lo: Option<Rat>, hi: Option<Rat> }
    let mut cells: Vec<Cell> = Vec::new();
    for piece in pieces {
        let mut spans = 0u32;
        let (point, lo, hi) = match piece {
            Piece::Point(value) => {
                for (index, interval) in intervals.iter().enumerate() {
                    if interval.spans(&value)? {
                        spans |= 1 << index;
                    }
                }
                (Some(value), None, None)
            }
            Piece::Open(lo, hi) => {
                for (index, interval) in intervals.iter().enumerate() {
                    if interval.spans_open_gap(lo.as_ref(), hi.as_ref())? {
                        spans |= 1 << index;
                    }
                }
                (None, lo, hi)
            }
        };
        cells.push(Cell { spans, point, lo, hi });
    }
    let sensitive = body_sensitive.iter().enumerate()
        .fold(0u32, |mask, (index, &flag)| if flag { mask | (1 << index) } else { mask });
    for set in 1u32..(1u32 << k) {
        let member = |index: usize| set & (1 << index) != 0;
        let closed = (0..k).all(|i| !member(i) || (0..k).all(|j| member(j) || !inclusion(i, j)));
        if !closed {
            continue;
        }
        if (0..k).any(|i| member(i) && (i..k).any(|j| member(j) && disjoint(i, j))) {
            continue;
        }
        // A present cover clause `A -> B1 ∨ … ∨ values` forces a non-value
        // node labelled `A` to carry one of the range heads.
        if covers.iter().any(|(body, heads)| member(*body) && !heads.iter().any(|&h| member(h))) {
            continue;
        }
        let included_strata = (0..k)
            .filter(|&i| member(i))
            .fold(0b1111u8, |mask, i| mask & intervals[i].strata);
        let excluded = sensitive & !set;
        let mut available: u128 = 0;
        if included_strata != 0 {
            for cell in &cells {
                if cell.spans & set != set {
                    continue;
                }
                let blocking = cell.spans & excluded;
                let blocked_strata = (0..k)
                    .filter(|&j| blocking & (1 << j) != 0)
                    .fold(0u8, |mask, j| mask | intervals[j].strata);
                let remaining_strata = included_strata & !blocked_strata;
                if remaining_strata == 0 {
                    continue;
                }
                match &cell.point {
                    Some(value) => {
                        if (remaining_strata & rat_stratum(value) == 0)
                            || values.iter().any(|literal| literal == value)
                        {
                            continue;
                        }
                        available = available.saturating_add(1);
                    }
                    None => {
                        if remaining_strata & STRATA_DENSE != 0 {
                            // Infinitely many values in at least one dense stratum
                            // (`D\Z`, `Q\D`, or `R\Q`) remain; finitely many literals
                            // cannot exhaust them.
                            available = u128::MAX;
                            continue;
                        }
                        let count = integers_strictly_between(cell.lo.as_ref(), cell.hi.as_ref())?;
                        let mut occupied = 0u128;
                        for literal in &values {
                            if !literal.is_integer() { continue; }
                            let above = match &cell.lo { Some(lo) => lo.lt(literal)?, None => true };
                            let below = match &cell.hi { Some(hi) => literal.lt(hi)?, None => true };
                            if above && below { occupied += 1; }
                        }
                        available = available.saturating_add(count.saturating_sub(occupied));
                    }
                }
            }
        }
        if available < required {
            if std::env::var_os("KM_BRIDGE_PROGRESS").is_some() {
                let labels: Vec<&str> = (0..k).filter(|&index| member(index)).map(|index| ranges[index]).collect();
                eprintln!("BRIDGE-DECIMAL-CELL: label={labels:?} available={available} required={required}");
            }
            return Some(false);
        }
    }
    Some(true)
}

/// Exact cell certificate for the IEEE ranges of one width.
///
/// The completion bridge treats data ranges as atomic concepts related only
/// by the pairwise inclusion/disjointness clauses present in its input. A
/// completion graph can therefore label a data node with any set `S` of
/// ranges that is closed under the present inclusions and contains no
/// present disjoint pair. Translating that graph into an OWL model replaces
/// the node by a concrete value `v`; this is faithful when
///
/// * `v` lies in every range of `S` (positive/head occurrences), and
/// * `v` lies in no body-sensitive range outside `S` (a range with a
///   negative-polarity occurrence, i.e. an HT body occurrence other than a
///   pure relation clause), and
/// * `v` is none of the literal values present in the vocabulary (so value
///   concepts and singleton merges keep their abstract truth).
///
/// At most two sibling data nodes are ever forced distinct in the admitted
/// fragment (data cardinalities are bounded by two), so the caller requires
/// `required = 2` such values when the input can force two distinct data
/// successors, and `1` otherwise (then unforced data siblings may share a
/// value and only body-sensitive literals need to be avoided).
/// Values are counted exactly over binary32/binary64 ranks, with `NaN` as a
/// separate single value that only the unrestricted named range contains.
///
/// `None` means the certificate could not be evaluated (unknown range,
/// mixed widths, or more than 16 ranges); callers must fail closed.
pub(crate) fn bridge_ieee_cells_realizable(
    ranges: &[&str],
    body_sensitive: &[bool],
    inclusion: &dyn Fn(usize, usize) -> bool,
    disjoint: &dyn Fn(usize, usize) -> bool,
    literals: &[&str],
    required: u128,
) -> Option<bool> {
    if ranges.is_empty() {
        return Some(true);
    }
    if ranges.len() > 16 || body_sensitive.len() != ranges.len() {
        return None;
    }
    let intervals: Vec<FloatRange> = ranges.iter().map(|name| bridge_ieee_interval(name))
        .collect::<Option<_>>()?;
    let part = intervals[0].part;
    if intervals.iter().any(|range| range.part != part) {
        return None;
    }
    let full = FloatRange::full(part);
    // Literal values of this width, by rank (finite/infinite) or NaN.
    let mut literal_ranks: Vec<u64> = Vec::new();
    let mut literal_nan = false;
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else { continue };
        let Some((value, _)) = parse_literal(token) else { continue };
        match full.value_bits(&value) {
            Some((_, true)) => literal_nan = true,
            Some((bits, false)) => literal_ranks.push(FloatRange::rank(bits, part)),
            None => {}
        }
    }
    literal_ranks.sort_unstable();
    literal_ranks.dedup();
    // Elementary segments of [full.lo, full.hi] on which every interval's
    // membership is constant.
    let mut cuts: Vec<u128> = vec![full.lo as u128, full.hi as u128 + 1];
    for range in &intervals {
        if range.lo <= range.hi {
            cuts.push((range.lo.max(full.lo)) as u128);
            cuts.push((range.hi.min(full.hi)) as u128 + 1);
        }
    }
    cuts.retain(|&cut| cut >= full.lo as u128 && cut <= full.hi as u128 + 1);
    cuts.sort_unstable();
    cuts.dedup();
    let mut counts: std::collections::HashMap<u32, u128> = std::collections::HashMap::new();
    for window in cuts.windows(2) {
        let (start, end) = (window[0], window[1]); // [start, end)
        let mask = intervals.iter().enumerate().fold(0u32, |mask, (index, range)| {
            if range.lo <= range.hi && range.lo as u128 <= start && start <= range.hi as u128 {
                mask | (1 << index)
            } else {
                mask
            }
        });
        let occupied = literal_ranks.iter()
            .filter(|&&rank| start <= rank as u128 && (rank as u128) < end).count() as u128;
        *counts.entry(mask).or_default() += (end - start) - occupied;
    }
    let nan_mask = intervals.iter().enumerate()
        .fold(0u32, |mask, (index, range)| if range.nan { mask | (1 << index) } else { mask });
    if !literal_nan {
        *counts.entry(nan_mask).or_default() += 1;
    }
    let sensitive = body_sensitive.iter().enumerate()
        .fold(0u32, |mask, (index, &flag)| if flag { mask | (1 << index) } else { mask });
    let k = ranges.len();
    for set in 1u32..(1u32 << k) {
        let member = |index: usize| set & (1 << index) != 0;
        let closed = (0..k).all(|i| !member(i) || (0..k).all(|j| member(j) || !inclusion(i, j)));
        if !closed {
            continue;
        }
        let clash = (0..k).any(|i| member(i) && (i..k).any(|j| member(j) && disjoint(i, j)));
        if clash {
            continue;
        }
        let available: u128 = counts.iter()
            .filter(|(&vector, _)| vector & set == set && (vector & !set & sensitive) == 0)
            .map(|(_, &count)| count)
            .sum();
        if available < required {
            return Some(false);
        }
    }
    Some(true)
}

/// Cell path of [`bridge_ieee_cells_realizable`] for one IEEE width, used
/// when the frontend emitted ordered cells (`vocabulary::ieee_cells`) and
/// the vocabulary is too large for the label enumeration. `ranges` are all
/// IEEE ranges of the width in the input (not one role group). A member is
/// *atomic* when the present clauses relate it to every other member by
/// inclusion or disjointness; because those clauses are valid in the
/// datatype map, every other nonempty member then contains it or misses it.
/// When every non-atomic member has a present cover whose range heads are
/// all atomic, every admissible label that meets the width contains an
/// atomic `C` (directly or through a cover; a value head makes the node a
/// value node, decided by the singleton and value relation clauses), and the
/// present clauses fix its members to exactly the ranges that include `C`.
/// Every value of `C` lies in exactly those ranges, so it suffices that each
/// atomic member holds `required` values outside `literals`. `None` = not
/// applicable (the caller keeps the enumeration).
pub(crate) fn bridge_ieee_cells_by_atoms(
    ranges: &[&str],
    inclusion: &dyn Fn(usize, usize) -> bool,
    disjoint: &dyn Fn(usize, usize) -> bool,
    literals: &[&str],
    required: u128,
    covers: &[(usize, Vec<usize>)],
) -> Option<bool> {
    let k = ranges.len();
    if k == 0 {
        return Some(true);
    }
    let intervals: Vec<FloatRange> = ranges.iter().map(|name| bridge_ieee_interval(name))
        .collect::<Option<_>>()?;
    let part = intervals[0].part;
    if intervals.iter().any(|range| range.part != part) {
        return None;
    }
    let atomic: Vec<bool> = (0..k)
        .map(|i| (0..k).all(|j| i == j || inclusion(i, j) || disjoint(i, j)))
        .collect();
    let covered = (0..k).all(|i| atomic[i] || covers.iter().any(|(body, heads)|
        *body == i && !heads.is_empty() && heads.iter().all(|&head| atomic[head])));
    if !covered {
        return None;
    }
    let full = FloatRange::full(part);
    let mut literal_ranks: Vec<u64> = Vec::new();
    let mut literal_nan = false;
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else { continue };
        let Some((value, _)) = parse_literal(token) else { continue };
        match full.value_bits(&value) {
            Some((_, true)) => literal_nan = true,
            Some((bits, false)) => literal_ranks.push(FloatRange::rank(bits, part)),
            None => {}
        }
    }
    literal_ranks.sort_unstable();
    literal_ranks.dedup();
    for (index, range) in intervals.iter().enumerate() {
        if !atomic[index] {
            continue;
        }
        let mut free: u128 = 0;
        if range.lo <= range.hi {
            let size = (range.hi - range.lo) as u128 + 1;
            let occupied = literal_ranks.iter().filter(|&&rank| range.lo <= rank && rank <= range.hi).count() as u128;
            free += size - occupied;
        }
        if range.nan && !literal_nan {
            free += 1;
        }
        if free < required {
            if std::env::var_os("KM_BRIDGE_PROGRESS").is_some() {
                eprintln!("BRIDGE-IEEE-CELL: atomic={} free={free} required={required}", ranges[index]);
            }
            return Some(false);
        }
    }
    Some(true)
}

/// Number of values of the IEEE range `name` that are none of `literals`
/// (`NaN` counts as one value of a range that holds it). `None` when `name`
/// is no IEEE range of the bridge map.
pub(crate) fn bridge_ieee_free_capacity(name: &str, literals: &[&str]) -> Option<u128> {
    let range = bridge_ieee_interval(name)?;
    let full = FloatRange::full(range.part);
    let mut ranks: Vec<u64> = Vec::new();
    let mut literal_nan = false;
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else { continue };
        let Some((value, _)) = parse_literal(token) else { continue };
        match full.value_bits(&value) {
            Some((_, true)) => literal_nan = true,
            Some((bits, false)) => ranks.push(FloatRange::rank(bits, range.part)),
            None => {}
        }
    }
    ranks.sort_unstable();
    ranks.dedup();
    let mut free: u128 = 0;
    if range.lo <= range.hi {
        let size = (range.hi - range.lo) as u128 + 1;
        let occupied = ranks.iter().filter(|&&rank| range.lo <= rank && rank <= range.hi).count() as u128;
        free += size - occupied;
    }
    if range.nan && !literal_nan {
        free += 1;
    }
    Some(free)
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedBridgeAtomic {
    pub family: &'static str,
    range: Option<DRange>,
    pub is_ieee_range: bool,
    pub is_decimal_range: bool,
    pub is_string_lang: bool,
    pub is_decided_string_range: bool,
    pub is_facet_range: bool,
    pub has_tbox_finite_values: bool,
    pub complement_operand_family: Option<&'static str>,
}

impl ParsedBridgeAtomic {
    pub(crate) fn of(name: &str) -> Option<Self> {
        let family = bridge_tbox_atomic_family(name)?;
        let range = bridge_exact_atomic_range(name);
        let is_val = name.starts_with("__dt__val__");
        let is_complex = name.starts_with("__dt__c__");
        let is_ieee_range = !is_val
            && matches!(family, "float" | "double")
            && match range.as_ref() {
                Some(DRange::Float(_)) => true,
                Some(DRange::Named(datatype)) => {
                    matches!(datatype.part, Partition::Float32 | Partition::Float64)
                }
                _ => false,
            };
        let is_decimal_range = !is_val
            && family == "decimal"
            && match range.as_ref() {
                Some(DRange::Num(_)) => true,
                Some(DRange::Named(datatype)) => {
                    datatype.part == Partition::Numeric
                        && !matches!(datatype.kind, "float" | "double")
                }
                Some(DRange::Intersection(members)) if dense_band(members) => true,
                _ => false,
            };
        let is_string_lang = !is_val && matches!(range.as_ref(), Some(DRange::Lang(_)));
        let is_decided_string_range = !is_val
            && family == "string"
            && match range.as_ref() {
                Some(DRange::Lang(_)) => true,
                Some(DRange::Named(datatype)) => matches!(
                    datatype.kind,
                    "string" | "normalizedString" | "token"
                ),
                _ => false,
            };
        let is_facet_range = is_complex
            && match range.as_ref() {
                Some(DRange::Float(_) | DRange::Num(_) | DRange::Lang(_)) => true,
                Some(DRange::Intersection(members)) if dense_band(members) => true,
                _ => false,
            };
        let has_tbox_finite_values =
            is_complex && (family == "finite" || bridge_tbox_finite_values(name).is_some());
        let complement_operand_family = bridge_exact_complement_operand(name)
            .and_then(|operand| bridge_tbox_atomic_family(&operand));
        Some(Self {
            family,
            range,
            is_ieee_range,
            is_decimal_range,
            is_string_lang,
            is_decided_string_range,
            is_facet_range,
            has_tbox_finite_values,
            complement_operand_family,
        })
    }

    pub(crate) fn subsumed(&self, sup: &Self) -> Option<bool> {
        range_subsumed(self.range.as_ref()?, sup.range.as_ref()?)
    }

    pub(crate) fn disjoint(&self, right: &Self) -> Option<bool> {
        range_disjoint(self.range.as_ref()?, right.range.as_ref()?)
    }
}

struct ParsedBridgeValue {
    raw: Val,
    is_extended: bool,
    exact_ok: bool,
}

impl ParsedBridgeValue {
    fn of(name: &str) -> Option<Self> {
        if !bridge_tbox_atomic_name(name) {
            return None;
        }
        let literal = name.strip_prefix("__dt__val__")?;
        let (value, datatype) = parse_literal(literal)?;
        let builtin = datatype.as_deref().and_then(builtin_datatype_key);
        let is_extended = matches!(
            (&value, builtin),
            (
                Val::Float32(_)
                    | Val::Float64(_)
                    | Val::Num(_)
                    | Val::DateTime(_)
                    | Val::Uri(_)
                    | Val::Xml(_)
                    | Val::HexBinary(_)
                    | Val::Base64Binary(_),
                _,
            ) | (Val::Str(_, Some(_)), None | Some("rdf:PlainLiteral"))
                | (
                    Val::Str(_, None),
                    Some(
                        "rdf:PlainLiteral"
                            | "normalizedString"
                            | "token"
                            | "language"
                            | "Name"
                            | "NCName"
                            | "NMTOKEN",
                    ),
                )
        );
        let exact_ok = match (&value, builtin) {
            (Val::Bool(_), Some("boolean")) => true,
            (Val::Num(number), Some("integer")) if number.is_integer() => true,
            (Val::Str(_, None), Some("string")) => true,
            (Val::Str(_, None), None) if datatype.is_none() => true,
            _ => false,
        };
        Some(Self {
            raw: value,
            is_extended,
            exact_ok,
        })
    }

    fn equal(&self, other: &Self) -> Option<bool> {
        if self.is_extended || other.is_extended || (self.exact_ok && other.exact_ok) {
            val_eq(&self.raw, &other.raw)
        } else {
            None
        }
    }
}

fn bridge_exact_atomic_range(name: &str) -> Option<DRange> {
    match classify_name(name)? {
        DtEntry::Range(_, range) => Some(range),
        DtEntry::Value(_, value) => Some(DRange::OneOf(vec![value])),
    }
}

/// Exact subset relation between two atomic bridge datatype symbols.
///
/// Unlike [`bridge_exact_atomic_family`], this preserves direction in the
/// numeric tower (`positiveInteger <= nonNegativeInteger <= integer <=
/// decimal`) and checks literal membership through the same OWL 2 datatype
/// implementation that emits the frontend relation clauses.
pub(crate) fn bridge_exact_atomic_subsumed(sub: &str, sup: &str) -> Option<bool> {
    if !bridge_tbox_atomic_name(sub) || !bridge_tbox_atomic_name(sup) {
        return None;
    }
    if sub == sup {
        return Some(true);
    }
    range_subsumed(
        &bridge_exact_atomic_range(sub)?,
        &bridge_exact_atomic_range(sup)?,
    )
}

/// Exact disjointness relation for two admitted atomic bridge datatype
/// symbols. `None` remains a fail-closed unknown.
pub(crate) fn bridge_exact_atomic_disjoint(left: &str, right: &str) -> Option<bool> {
    if !bridge_tbox_atomic_name(left) || !bridge_tbox_atomic_name(right) {
        return None;
    }
    range_disjoint(
        &bridge_exact_atomic_range(left)?,
        &bridge_exact_atomic_range(right)?,
    )
}

/// Equality in the deliberately narrow literal value fragment used by exact
/// certificates.  `None` means that lexical-to-value canonicalisation is not
/// fully represented and callers must not infer either equality or
/// disjointness.  In particular this excludes XML whitespace-derived strings
/// and IEEE float/double values.
pub(crate) fn exact_literal_value_equal(left: &str, right: &str) -> Option<bool> {
    fn exact_value(literal: &str) -> Option<Val> {
        let (value, datatype) = parse_literal(literal)?;
        let builtin = datatype.as_deref().and_then(builtin_datatype_key);
        match (&value, builtin) {
            (Val::Bool(_), Some("boolean")) => Some(value),
            (Val::Num(number), Some("integer")) if number.is_integer() => Some(value),
            (Val::Str(_, None), Some("string")) => Some(value),
            // OWL functional syntax abbreviates xsd:string literals by
            // omitting the datatype; language-tagged literals stay separate.
            (Val::Str(_, None), None) if datatype.is_none() => Some(value),
            _ => None,
        }
    }

    let left = exact_value(left)?;
    let right = exact_value(right)?;
    val_eq(&left, &right)
}

/// Canonical value key in the exact narrow literal fragment of
/// [`exact_literal_value_equal`]. Two literals with keys are equal iff their
/// keys are equal (`Some(true)` / `Some(false)`); `None` when outside the exact
/// fragment.
pub(crate) fn exact_literal_value_key(literal: &str) -> Option<String> {
    let (value, datatype) = parse_literal(literal)?;
    let builtin = datatype.as_deref().and_then(builtin_datatype_key);
    let exact = match (&value, builtin) {
        (Val::Bool(_), Some("boolean")) => true,
        (Val::Num(number), Some("integer")) if number.is_integer() => true,
        (Val::Str(_, None), Some("string")) => true,
        (Val::Str(_, None), None) if datatype.is_none() => true,
        _ => false,
    };
    exact.then(|| value_key(&value)).flatten()
}

/// Canonical value key for [`literal_value_equal`]: two non-opaque literals
/// have `literal_value_equal(a, b) == Some(key(a) == key(b))`.
pub(crate) fn literal_value_key(literal: &str) -> Option<String> {
    let (value, _) = parse_literal(literal)?;
    value_key(&value)
}

/// Value equality of two literals of any datatype the literal parser knows.
pub(crate) fn literal_value_equal(left: &str, right: &str) -> Option<bool> {
    let left = parse_literal(left)?.0;
    let right = parse_literal(right)?.0;
    val_eq(&left, &right)
}

pub(crate) fn exact_ieee_literal(literal: &str) -> bool {
    matches!(parse_literal(literal), Some((Val::Float32(_) | Val::Float64(_), _)))
}
pub(crate) fn exact_datetime_literal(literal: &str) -> bool {
    matches!(parse_literal(literal), Some((Val::DateTime(_), _)))
}
pub(crate) fn exact_binary_literal(literal: &str) -> bool {
    matches!(
        parse_literal(literal),
        Some((Val::HexBinary(_) | Val::Base64Binary(_), _))
    )
}

pub(crate) fn bridge_exact_value_equal(left: &str, right: &str) -> Option<bool> {
    if !bridge_tbox_atomic_name(left) || !bridge_tbox_atomic_name(right) {
        return None;
    }
    let left = left.strip_prefix("__dt__val__")?;
    let right = right.strip_prefix("__dt__val__")?;
    let left_value = parse_literal(left)?.0;
    let right_value = parse_literal(right)?.0;
    // Atomic admission above has checked integer lexical forms and subtype
    // bounds. Their exact rational values preserve cross-datatype identity.
    // IEEE values compare by identity of the parsed binary32/binary64 datum
    // (OWL 2 section 4.2: +0 and -0 are distinct data values, NaN is one
    // value identical to itself); the two widths are disjoint value spaces.
    if matches!(
        left_value,
        Val::Float32(_)
            | Val::Float64(_)
            | Val::Num(_)
            | Val::DateTime(_)
            | Val::Uri(_)
            | Val::Xml(_)
            | Val::HexBinary(_)
            | Val::Base64Binary(_)
            | Val::Str(..)
    ) || matches!(
        right_value,
        Val::Float32(_)
            | Val::Float64(_)
            | Val::Num(_)
            | Val::DateTime(_)
            | Val::Uri(_)
            | Val::Xml(_)
            | Val::HexBinary(_)
            | Val::Base64Binary(_)
            | Val::Str(..)
    ) {
        return val_eq(&left_value, &right_value);
    }
    exact_literal_value_equal(left, right)
}

fn cx(name: &str) -> Atom {
    Atom::Concept(name.to_string(), Term::Var("x".to_string()))
}

/// Singleton clause for a value concept: a data node IS its value, so two
/// nodes carrying the same value concept are equal —
/// `__dt__val__v(z₁) ∧ __dt__val__v(z₂) → z₁ ≈ z₂`.  This is what makes
/// finite-range counting clash: a cover plus value disjointness pins each
/// node to a value, and the singleton clauses merge nodes sharing one,
/// contradicting the `≉` witnesses of a `≥ n` restriction.
/// How the frontend writes the singleton of a value (docs/DATATYPES.md,
/// "Value singletons"; docs/CB-ALGORITHM-PROOF.md section 4.51).
#[derive(Clone, Copy, Debug)]
pub enum SingletonMode<'a> {
    /// Every value keeps its singleton clause.
    Keep,
    /// A fully decided value has no singleton clause (no construct forces
    /// two data successors apart; `DataValueSingletonElision.lean`). The
    /// data-property probe value keeps its singleton clause and also gets
    /// its local singletons over these data roles.
    Elide(&'a [String]),
    /// Every value keeps its singleton clause; a fully decided value and the
    /// data-property probe value also get their local singletons over these
    /// data roles ([`local_singleton_clause`]). The caller sets it only when
    /// no key compares values across elements (`DataSingLocal.lean`).
    Local(&'a [String]),
}

/// Upper bound on the local singleton clauses one vocabulary may add; past
/// it the remaining values keep only their singleton clause.
const LOCAL_SINGLETON_LIMIT: usize = 20_000;

/// The local singleton of value `name` over the data roles `p`, `q`:
/// `p(x,y0) ∧ q(x,y1) ∧ v(y0) ∧ v(y1) → y0 ≈ y1`. Two data successors of
/// one element that carry the value are equal. Unlike the singleton clause
/// it is guarded (every variable is joined to `x`), so the CB engine applies
/// it exactly; the CB reader leaves out the singleton clause of a value that
/// has local singletons (reasoner.rs `localized_value_singletons`).
/// `DataSingLocal.lean`: for a fully decided value, without keys, the local
/// singletons give the answers of the singleton clause (`local_subsumption_iff`);
/// for the fresh probe value of `--data-properties`, at every query element
/// (`fresh_subsumption_iff`).
pub(crate) fn local_singleton_clause(name: &str, p: &str, q: &str) -> DLClause {
    let x = Term::Var("x".to_string());
    let y0 = Term::Var("y0".to_string());
    let y1 = Term::Var("y1".to_string());
    clause(
        [
            Atom::Role(p.to_string(), x.clone(), y0.clone()),
            Atom::Role(q.to_string(), x, y1.clone()),
            Atom::Concept(name.to_string(), y0.clone()),
            Atom::Concept(name.to_string(), y1.clone()),
        ],
        [Atom::Eq(y0, y1)],
    )
}

/// The singleton clauses of value `name` under `mode`. `decided` is
/// [`value_fully_decided`] for it; `local` is the same with the
/// data-property probe value left out of the values it must be related to
/// (the probe value matters only at the query element, docs/CB-ALGORITHM-PROOF.md
/// section 4.51). `budget` counts the local clauses left.
fn push_singleton(out: &mut Vec<DLClause>, name: &str, decided: bool, local: bool, mode: SingletonMode,
    budget: &mut usize) {
    let local = local || is_data_property_probe_value(name);
    let (global, local, roles): (bool, bool, &[String]) = match mode {
        SingletonMode::Keep => (true, false, &[]),
        SingletonMode::Elide(roles) => (!decided, !decided && local, roles),
        SingletonMode::Local(roles) => (true, local, roles),
    };
    if global {
        out.push(singleton_clause(name));
    }
    // Both orders of every pair: the clauses for `p, q` and `q, p` are the
    // same clause up to renaming `y0`, `y1`, but the engine's Hyper fires
    // the one for `p, q` only on some of its two assignments (probe
    // s35_probes/l1: with the `p, q` order alone `A ⊑ ⊥` was missed).
    if local && !roles.is_empty() {
        let pairs = roles.len() * roles.len();
        if pairs <= *budget {
            *budget -= pairs;
            for p in roles {
                for q in roles {
                    out.push(local_singleton_clause(name, p, q));
                }
            }
        }
    }
}

fn singleton_clause(name: &str) -> DLClause {
    let z1 = Term::Var("y0".to_string());
    let z2 = Term::Var("y1".to_string());
    clause(
        [
            Atom::Concept(name.to_string(), z1.clone()),
            Atom::Concept(name.to_string(), z2.clone()),
        ],
        [Atom::Eq(z1, z2)],
    )
}

/// Check that the relation generator can decide every pair in this vocabulary.
/// This checks value equality, membership and range relations only. It does not
/// certify a concrete-domain model, source coverage, or worker admission.
pub fn datatype_relations_decidable(names: &BTreeSet<String>) -> Result<(), String> {
    let entries: Vec<_> = names.iter().map(|name| classify_name(name)
        .ok_or_else(|| format!("unrecognized datatype concept: {name}")))
        .collect::<Result<_, _>>()?;
    for (i, left) in entries.iter().enumerate() {
        for right in entries.iter().skip(i) {
            let decided = match (left, right) {
                (DtEntry::Value(_, a), DtEntry::Value(_, b)) => val_eq(a, b).is_some(),
                (DtEntry::Value(_, value), DtEntry::Range(_, range))
                | (DtEntry::Range(_, range), DtEntry::Value(_, value)) =>
                    val_in_range(value, range).is_some(),
                (DtEntry::Range(_, a), DtEntry::Range(_, b)) =>
                    range_subsumed(a, b).is_some() && range_subsumed(b, a).is_some()
                        && range_disjoint(a, b).is_some(),
            };
            if !decided {
                return Err(format!("undecided datatype relation at vocabulary indices {i}"));
            }
        }
    }
    Ok(())
}

/// Exact truth of this vocabulary at one concrete literal value. Restrict the
/// literal decoder to the bridge's exact value fragment; unknown membership
/// or an opaque vocabulary value yields no realization evidence.
pub(crate) fn finite_literal_datatype_truth(literal: &str, names: &[String]) -> Option<Vec<bool>> {
    if !bridge_exact_atomic_name(&format!("__dt__val__{literal}")) { return None; }
    let (value, _) = parse_literal(literal)?;
    names.iter().map(|name| match classify_name(name)? {
        DtEntry::Value(_, other) => {
            if !bridge_exact_atomic_name(name) { return None; }
            val_eq(&value, &other)
        }
        DtEntry::Range(_, range) => val_in_range(&value, &range),
    }).collect()
}

/// Membership of one asserted literal in each data range, and equality with
/// each value token, of `names` (`__dt__` concept names). `None` when the
/// literal is opaque or ill-typed or any entry is undecided: such a literal
/// has no profile and keeps its own identity (see `literal_profiles`).
pub(crate) fn literal_value_profile(literal: &str, names: &[String]) -> Option<Vec<bool>> {
    let (value, _) = parse_literal(literal)?;
    if matches!(value, Val::Opaque(_)) {
        return None;
    }
    names.iter().map(|name| match classify_name(name)? {
        DtEntry::Value(_, other) => val_eq(&value, &other),
        DtEntry::Range(_, range) => val_in_range(&value, &range),
    }).collect()
}

#[cfg(test)]
mod finite_literal_realization_tests {
    use super::*;
    #[test]
    fn concrete_profiles_preserve_rounding_signed_zero_and_range_membership() {
        let _test_env = crate::test_env::read();
        let names = vec!["__dt__val__\"16777217\"^^xsd:float".into(),
            "__dt__val__\"0\"^^xsd:float".into(), "__dt__val__\"-0\"^^xsd:float".into(),
            "__dt__float".into(), "__dt__double".into(), "__dt__string".into()];
        assert_eq!(finite_literal_datatype_truth("\"16777216\"^^xsd:float", &names), Some(vec![true,false,false,true,false,false]));
        assert_eq!(finite_literal_datatype_truth("\"0\"^^xsd:float", &names), Some(vec![false,true,false,true,false,false]));
        assert_eq!(finite_literal_datatype_truth("\"-0\"^^xsd:float", &names), Some(vec![false,false,true,true,false,false]));
        assert_eq!(finite_literal_datatype_truth("\"text\"^^xsd:string", &names), Some(vec![false,false,false,false,false,true]));
    }
    #[test]
    fn opaque_values_and_unknown_ranges_do_not_produce_evidence() {
        let _test_env = crate::test_env::read();
        assert!(finite_literal_datatype_truth("\"NULL\"^^rdfs:Literal", &[]).is_none());
        assert!(finite_literal_datatype_truth("\"x\"^^xsd:string", &["__dt__unknown".into()]).is_none());
        assert!(finite_literal_datatype_truth("\"x\"^^xsd:string", &["__dt__val__\"x\"^^rdfs:Literal".into()]).is_none());
    }
}

/// Member concept names of a `DataUnionOf` whose members are all named
/// datatypes; `None` for any other symbol.
pub(crate) fn union_member_names(name: &str) -> Option<Vec<String>> {
    let text = name.strip_prefix("__dt__c__")?;
    let mut parser = Parser::new(text);
    let Node::List("DataUnionOf", args) = parser.parse().ok()? else { return None };
    if args.len() < 2 {
        return None;
    }
    args.iter()
        .map(|arg| arg.as_atom().map(|atom| format!("__dt__{}", datatype_concept_key(atom))))
        .collect()
}

/// The internal name of the operand of a `DataComplementOf` range concept:
/// `__dt__c__DataComplementOf(R)` gives `R`'s own `__dt__` name (a named
/// datatype key or the canonical text of a complex range). `None` for any
/// other symbol.
pub(crate) fn complement_operand_name(name: &str) -> Option<String> {
    let text = name.strip_prefix("__dt__c__")?;
    let mut parser = Parser::new(text);
    let Node::List("DataComplementOf", args) = parser.parse().ok()? else { return None };
    let [operand] = args.as_slice() else { return None };
    Some(match operand {
        Node::Atom(atom) => format!("__dt__{}", datatype_concept_key(atom)),
        list => format!("__dt__c__{}", super::parse::serialize_node(list)),
    })
}

/// Whether `name` is the concept of a `DataComplementOf` range. Its
/// excluded middle `→ ¬R(x) ∨ R(x)` is emitted unrelativized: on an object
/// node it only places the node on the complement side (see `sorts`).
pub(crate) fn is_complement_range(name: &str) -> bool {
    name.starts_with("__dt__c__DataComplementOf(")
}

/// `true` when `range` is a `DataUnionOf` of named datatypes and `head`
/// names every member: then `range(x) -> head` is valid.
pub(crate) fn bridge_exact_union_cover(range: &str, head: &[&str]) -> bool {
    union_member_names(range).is_some_and(|members|
        members.iter().all(|member| head.contains(&member.as_str())))
}

/// `true` when `range` is a decimal-tower range (or dense band) of the bridge
/// map and the decimal-tower ranges, dense bands, and numeric values named in
/// `heads` together contain every value of `range`: the cover clause
/// `range → ⋁ heads` is then valid in every model of the datatype map. This is
/// the shape of the ordered-cell cover `R → c₁ ∨ … ∨ cₖ` of
/// `vocabulary::decimal_cells` across all four strata of the OWL 2 decimal
/// tower (`Z`, `D\Z`, `Q\D`, `R\Q`).
///
/// Decision. Every name involved denotes `I ∩ S` for an interval `I` with
/// rational endpoints and a subset `S` of the four strata. Cut the real line at
/// every finite endpoint of every name and at every head value. Every point cut
/// `c` belongs to its own rational stratum (`rat_stratum(c)`), and every open
/// gap `(lo, hi)` lies inside or outside each `I` uniformly (`spans_open_gap`)
/// with infinitely many values in each of `D\Z`, `Q\D`, `R\Q` and
/// `integers_strictly_between(lo, hi)` values in `Z`. `range ⊆ ⋃ heads` holds
/// iff every cut point in `range` lies in some head and, on every open gap
/// spanned by `range`, every nonempty stratum of `range` is covered by the
/// union of the strata of the heads spanning that gap. Arithmetic overflow or
/// an unrecognized head returns `false` (defer).
pub(crate) fn bridge_exact_decimal_cell_cover(range: &str, heads: &[&str]) -> bool {
    fn endpoints(interval: &DecimalInterval, out: &mut Vec<Rat>) {
        out.extend(interval.lo.map(|(bound, _)| bound));
        out.extend(interval.hi.map(|(bound, _)| bound));
    }
    if range.starts_with("__dt__val__") || bridge_tbox_atomic_family(range) != Some("decimal") {
        return false;
    }
    let Some(outer) = DecimalInterval::of(range) else { return false };
    let mut cuts: Vec<Rat> = Vec::new();
    endpoints(&outer, &mut cuts);
    let mut parts: Vec<DecimalInterval> = Vec::new();
    for head in heads {
        if !bridge_tbox_atomic_name(head) {
            return false;
        }
        if let Some(inner) = DecimalInterval::of(head) {
            endpoints(&inner, &mut cuts);
            parts.push(inner);
            continue;
        }
        match classify_name(head) {
            Some(DtEntry::Value(_, Val::Num(value))) => {
                cuts.push(value);
                parts.push(DecimalInterval {
                    strata: rat_stratum(&value),
                    lo: Some((value, true)),
                    hi: Some((value, true)),
                });
            }
            _ => return false,
        }
    }
    let mut failed = false;
    cuts.sort_by(|a, b| rat_cmp(a, b).unwrap_or_else(|| { failed = true; std::cmp::Ordering::Equal }));
    if failed {
        return false;
    }
    cuts.dedup();
    for cut in &cuts {
        match outer.contains(cut) {
            Some(false) => {}
            Some(true) => {
                if !parts.iter().any(|part| part.contains(cut) == Some(true)) {
                    return false;
                }
            }
            None => return false,
        }
    }
    let gap_covered = |lo: Option<&Rat>, hi: Option<&Rat>| -> bool {
        let Some(outer_spans) = outer.spans_open_gap(lo, hi) else { return false };
        if !outer_spans {
            return true;
        }
        let Some(ints) = integers_strictly_between(lo, hi) else { return false };
        let needed_strata = if ints > 0 {
            outer.strata
        } else {
            outer.strata & !STRATUM_INT
        };
        if needed_strata == 0 {
            return true;
        }
        let mut covered_strata = 0u8;
        for part in &parts {
            let Some(spans) = part.spans_open_gap(lo, hi) else { return false };
            if spans {
                covered_strata |= part.strata;
            }
        }
        (needed_strata & !covered_strata) == 0
    };
    let mut previous: Option<Rat> = None;
    for cut in &cuts {
        if !gap_covered(previous.as_ref(), Some(cut)) {
            return false;
        }
        previous = Some(*cut);
    }
    gap_covered(previous.as_ref(), None)
}

/// `true` when `range` is an untagged string range of the bridge map
/// (`DRange::Lang`, `xsd:string`, `xsd:normalizedString`, or `xsd:token`) and
/// the untagged string ranges / string values in `heads` together cover every
/// value of `range` (`range ⊆ ⋃ heads`). In particular, `heads = &[]` holds
/// iff `range` is empty (certifying empty-range clauses `L(x) → ⊥`).
pub(crate) fn bridge_exact_string_cell_cover(range: &str, heads: &[&str]) -> bool {
    if range.starts_with("__dt__val__") || bridge_tbox_atomic_family(range) != Some("string") {
        return false;
    }
    let Some(outer_range) = bridge_exact_atomic_range(range) else {
        return false;
    };
    let Some((outer_lang, false)) = string_side(&outer_range) else {
        return false;
    };
    if heads.is_empty() {
        return outer_lang.is_empty();
    }
    let mut part_langs: Vec<std::sync::Arc<strlang::Lang>> = Vec::with_capacity(heads.len());
    for head in heads {
        if !bridge_tbox_atomic_name(head) {
            return false;
        }
        let Some(inner_range) = bridge_exact_atomic_range(head) else {
            return false;
        };
        let Some((inner_lang, false)) = string_side(&inner_range) else {
            return false;
        };
        part_langs.push(inner_lang);
    }
    let refs: Vec<&strlang::Lang> = part_langs.iter().map(|l| l.as_ref()).collect();
    let Some(union_lang) = strlang::Lang::combine(&refs, |inside| inside.iter().any(|&b| b)) else {
        return false;
    };
    outer_lang.subset_of(&union_lang) == Some(true)
}

/// Collect deduplicated untagged string literal values from `literals`
/// (`__dt__val__...`). Returns `None` if an opaque string-partition literal
/// is encountered (fail closed).
fn bridge_string_literal_values(literals: &[&str]) -> Option<BTreeSet<String>> {
    let mut values = BTreeSet::new();
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else {
            continue;
        };
        match parse_literal(token) {
            Some((Val::Str(word, None), _)) => {
                values.insert(unescaped(&word));
            }
            Some((Val::Opaque(_), datatype))
                if datatype
                    .as_deref()
                    .and_then(builtin_datatype_key)
                    .and_then(named_dt_kind)
                    .is_some_and(|d| d.part == Partition::Strings) =>
            {
                return None;
            }
            _ => {}
        }
    }
    Some(values)
}

/// Number of untagged string values of `name` that are not among `literals`.
/// Returns `Some(u128::MAX)` for infinite languages and `None` when `name` is
/// outside the decided untagged string fragment or an opaque string literal
/// prevents exact counting (fail closed).
pub(crate) fn bridge_string_free_capacity(name: &str, literals: &[&str]) -> Option<u128> {
    if name.starts_with("__dt__val__") || bridge_tbox_atomic_family(name) != Some("string") {
        return None;
    }
    let (lang, false) = string_side(&bridge_exact_atomic_range(name)?)? else {
        return None;
    };
    let size = lang.size()?;
    let values = bridge_string_literal_values(literals)?;
    if size == u128::MAX {
        return Some(u128::MAX);
    }
    let occupied = values.iter().filter(|s| lang.contains(s)).count() as u128;
    Some(size.saturating_sub(occupied))
}

/// Exact cell realizability certificate for untagged string ranges (including
/// `DRange::Lang` length/pattern restrictions and `xsd:string` /
/// `xsd:normalizedString` / `xsd:token`): the counterpart of
/// [`bridge_decimal_cells_realizable`] and [`bridge_ieee_cells_realizable`].
/// Every non-empty label set `S` closed under `inclusion`, clash-free under
/// `disjoint`, and consistent with `covers` must have at least `required`
/// concrete string values lying in every range of `S`, in no body-sensitive
/// range outside `S`, and distinct from every literal in `literals`.
pub(crate) fn bridge_string_cells_realizable(
    ranges: &[&str],
    body_sensitive: &[bool],
    inclusion: &dyn Fn(usize, usize) -> bool,
    disjoint: &dyn Fn(usize, usize) -> bool,
    literals: &[&str],
    required: u128,
    covers: &[(usize, Vec<usize>)],
) -> Option<bool> {
    if ranges.is_empty() {
        return Some(true);
    }
    if ranges.len() > 16 || body_sensitive.len() != ranges.len() {
        return None;
    }
    let mut langs: Vec<std::sync::Arc<strlang::Lang>> = Vec::with_capacity(ranges.len());
    for &name in ranges {
        let (lang, false) = string_side(&bridge_exact_atomic_range(name)?)? else {
            return None;
        };
        langs.push(lang);
    }
    let values = bridge_string_literal_values(literals)?;
    let k = ranges.len();
    let sensitive = body_sensitive
        .iter()
        .enumerate()
        .fold(0u32, |mask, (index, &flag)| if flag { mask | (1 << index) } else { mask });

    for set in 1u32..(1u32 << k) {
        let member = |index: usize| set & (1 << index) != 0;
        let closed = (0..k).all(|i| !member(i) || (0..k).all(|j| member(j) || !inclusion(i, j)));
        if !closed {
            continue;
        }
        if (0..k).any(|i| member(i) && (i..k).any(|j| member(j) && disjoint(i, j))) {
            continue;
        }
        if covers
            .iter()
            .any(|(body, heads)| member(*body) && !heads.iter().any(|&h| member(h)))
        {
            continue;
        }
        let excluded = sensitive & !set;
        let mut active_indices: Vec<(usize, bool)> = Vec::new();
        for i in 0..k {
            if member(i) {
                active_indices.push((i, true));
            } else if excluded & (1 << i) != 0 {
                active_indices.push((i, false));
            }
        }
        let cell_lang = if active_indices.len() == 1 && active_indices[0].1 {
            langs[active_indices[0].0].clone()
        } else {
            let active_refs: Vec<&strlang::Lang> =
                active_indices.iter().map(|&(i, _)| langs[i].as_ref()).collect();
            let want: Vec<bool> = active_indices.iter().map(|&(_, pos)| pos).collect();
            strlang::Lang::combine(&active_refs, |inside| inside == want.as_slice())?
        };
        let size = cell_lang.size()?;
        let available = if size == u128::MAX {
            u128::MAX
        } else {
            let occupied = values.iter().filter(|s| cell_lang.contains(s)).count() as u128;
            size.saturating_sub(occupied)
        };
        if available < required {
            if std::env::var_os("KM_BRIDGE_PROGRESS").is_some() {
                let labels: Vec<&str> = (0..k)
                    .filter(|&index| member(index))
                    .map(|index| ranges[index])
                    .collect();
                eprintln!(
                    "BRIDGE-STRING-CELL: label={labels:?} available={available} required={required}"
                );
            }
            return Some(false);
        }
    }
    Some(true)
}

/// Upper bound on the cells of one integral role group; larger non-laminar
/// groups fail closed as undecided rather than silently omitting covers.
const MAX_INTEGRAL_CELLS: usize = 512;

/// Whether a synthesized internal `__dt__` name (cell or cover value) lies
/// inside the decided fragment and classifies back to a concrete non-unknown
/// range or non-opaque value.
pub(crate) fn synthesized_name_valid(name: &str) -> bool {
    if vocabulary::name_status(name).is_err() {
        return false;
    }
    match classify_name(name) {
        Some(DtEntry::Range(_, range)) => !matches!(range, DRange::Unknown),
        Some(DtEntry::Value(_, value)) => !matches!(value, Val::Opaque(_)),
        None => false,
    }
}

/// Whether `name` classifies back cleanly inside the decided fragment as the
/// exact integral segment `(lo, hi)`.
fn integral_cell_denotes(name: &str, segment: (Option<i128>, Option<i128>)) -> bool {
    if !synthesized_name_valid(name) {
        return false;
    }
    match classify_name(name) {
        Some(DtEntry::Range(_, range)) => integral_interval(&range) == Some(segment),
        Some(DtEntry::Value(_, Val::Num(value))) => {
            value.is_integer() && segment == (Some(value.num), Some(value.num))
        }
        _ => false,
    }
}

/// Name of the integral cell `[lo, hi]` (`None` = unbounded).
fn integral_cell_name(lo: Option<i128>, hi: Option<i128>) -> String {
    match (lo, hi) {
        (Some(lo), Some(hi)) if lo == hi => format!("__dt__val__\"{lo}\"^^xsd:integer"),
        (None, None) => "__dt__integer".to_string(),
        (Some(lo), None) => format!("__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"{lo}\"^^xsd:integer)"),
        (None, Some(hi)) => format!("__dt__c__DatatypeRestriction(xsd:integer xsd:maxInclusive \"{hi}\"^^xsd:integer)"),
        (Some(lo), Some(hi)) => format!(
            "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"{lo}\"^^xsd:integer xsd:maxInclusive \"{hi}\"^^xsd:integer)"),
    }
}

/// Cell covers `(A, [C1..Cm])` for every integral range `A` of a role group
/// that another integral range of the group splits, plus any groups whose
/// integral cells could not be constructed within exact arithmetic or
/// `MAX_INTEGRAL_CELLS` (fail-closed `undecided`).
fn integral_cell_covers_checked(
    names: &BTreeSet<String>,
    groups: &[BTreeSet<String>],
) -> (Vec<(String, Vec<String>)>, Vec<(&'static str, String)>) {
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    let mut undecided: Vec<(&'static str, String)> = Vec::new();
    let mut seen: BTreeSet<(String, Vec<String>)> = BTreeSet::new();
    for (group_idx, group) in groups.iter().enumerate() {
        let mut ranges: Vec<(&String, (Option<i128>, Option<i128>))> = Vec::new();
        let mut integral_count = 0usize;
        let mut overflow = false;
        for name in names.iter().filter(|name| group.contains(*name) && !name.starts_with("__dt__val__")) {
            let Some(DtEntry::Range(_, range)) = classify_name(name) else { continue };
            let is_integral = match &range {
                DRange::Named(dt) => dt.part == Partition::Numeric && dt.integral,
                DRange::Num(r) => r.integral,
                _ => false,
            };
            if !is_integral {
                continue;
            }
            if DecimalInterval::from_drange(&range).is_some_and(|d| d.is_empty() == Some(true)) {
                continue;
            }
            integral_count += 1;
            match integral_interval(&range) {
                Some(interval) if !matches!(interval, (Some(lo), Some(hi)) if lo > hi) => {
                    ranges.push((name, interval));
                }
                Some(_) => {}
                None => overflow = true,
            }
        }
        if integral_count < 2 {
            continue;
        }
        if overflow {
            undecided.push(("an integral range endpoint outside the exact arithmetic", format!("role group {group_idx}")));
            continue;
        }
        if ranges.len() < 2 {
            continue;
        }
        let mut cuts: Vec<i128> = Vec::new();
        for (_, (lo, hi)) in &ranges {
            if let Some(lo) = lo { cuts.push(*lo); }
            if let Some(hi) = hi {
                match hi.checked_add(1) { Some(next) => cuts.push(next), None => overflow = true }
            }
        }
        if overflow {
            undecided.push(("an integral range endpoint outside the exact arithmetic", format!("role group {group_idx}")));
            continue;
        }
        cuts.sort_unstable();
        cuts.dedup();
        let mut segments: Vec<(Option<i128>, Option<i128>)> = Vec::new();
        let mut previous: Option<i128> = None;
        for &cut in &cuts {
            match cut.checked_sub(1) {
                Some(prev_hi) => {
                    segments.push((previous, Some(prev_hi)));
                    previous = Some(cut);
                }
                None => {
                    overflow = true;
                    break;
                }
            }
        }
        if overflow {
            undecided.push(("an integral range endpoint outside the exact arithmetic", format!("role group {group_idx}")));
            continue;
        }
        segments.push((previous, None));
        let inside = |segment: &(Option<i128>, Option<i128>), range: &(Option<i128>, Option<i128>)| {
            let lower = match (range.0, segment.0) { (None, _) => true, (Some(_), None) => false, (Some(r), Some(s)) => r <= s };
            let upper = match (range.1, segment.1) { (None, _) => true, (Some(_), None) => false, (Some(r), Some(s)) => s <= r };
            lower && upper
        };
        let segments: Vec<_> = segments.into_iter()
            .filter(|segment| ranges.iter().any(|(_, range)| inside(segment, range)))
            .collect();
        let any_split = ranges.iter().any(|(_, range)| {
            segments.iter().filter(|segment| inside(segment, range)).count() != 1
        });
        if !any_split {
            continue;
        }
        if segments.len() > MAX_INTEGRAL_CELLS {
            let seg_size = |s: &(Option<i128>, Option<i128>)| match (s.0, s.1) {
                (Some(lo), Some(hi)) => hi.abs_diff(lo).saturating_add(1),
                _ => u128::MAX,
            };
            let laminar = ranges.iter().enumerate().all(|(i, (_, a))| {
                ranges.iter().skip(i + 1).all(|(_, b)| {
                    let a_sub_b = inside(a, b);
                    let b_sub_a = inside(b, a);
                    let disj = matches!((a.1, b.0), (Some(ah), Some(bl)) if ah < bl)
                        || matches!((b.1, a.0), (Some(bh), Some(al)) if bh < al);
                    a_sub_b || b_sub_a || disj
                })
            }) && ranges.iter().all(|(_, outer)| {
                let inner: Vec<&(Option<i128>, Option<i128>)> = ranges.iter()
                    .map(|(_, r)| r)
                    .filter(|r| inside(r, outer) && !inside(outer, r))
                    .collect();
                segments.iter().any(|seg| {
                    seg_size(seg) >= (1u128 << 62)
                        && inside(seg, outer)
                        && inner.iter().all(|inn| !inside(seg, inn))
                })
            });
            if !laminar {
                undecided.push(("too many integral data cells in one role group", format!("role group {group_idx}")));
            }
            continue;
        }
        let cell_names: Vec<String> = segments.iter().map(|segment| {
            ranges.iter().find(|(_, range)| range == segment)
                .map(|(name, _)| (*name).clone())
                .unwrap_or_else(|| integral_cell_name(segment.0, segment.1))
        }).collect();
        // Post-construction round-trip invariant: every synthesized cell name
        // must lie in the decided fragment and classify back to its exact segment;
        // otherwise fail closed rather than emitting an unconstrained concept.
        if !segments.iter().zip(&cell_names).all(|(segment, cell)| integral_cell_denotes(cell, *segment)) {
            undecided.push((
                "an integral cell that its name does not denote exactly",
                format!("role group {group_idx}"),
            ));
            continue;
        }
        for (name, range) in &ranges {
            let heads: Vec<String> = segments.iter().zip(&cell_names)
                .filter(|(segment, _)| inside(segment, range))
                .map(|(_, cell)| cell.clone())
                .collect();
            if heads.len() == 1 && heads[0] == **name {
                continue; // the range is itself a cell
            }
            if seen.insert(((*name).clone(), heads.clone())) {
                out.push(((*name).clone(), heads));
            }
        }
    }
    (out, undecided)
}

/// Integral cell covers and any undecided integral-cell groups for a
/// `vocabulary::expand` result.
pub(crate) fn integral_cells_for_vocabulary(
    vocabulary: &vocabulary::DataVocabulary,
) -> (Vec<(String, Vec<String>)>, Vec<(&'static str, String)>) {
    let cell_groups: Vec<BTreeSet<String>> = match &vocabulary.groups {
        Some(groups) => groups.iter().enumerate()
            .filter(|(index, _)| !vocabulary.decimal_celled_groups.contains(index))
            .map(|(_, group)| group.clone())
            .collect(),
        None if vocabulary.decimal_celled_groups.contains(&0) => Vec::new(),
        None => vec![vocabulary.names.clone()],
    };
    integral_cell_covers_checked(&vocabulary.names, &cell_groups)
}

/// The integer interval `[lo, hi]` (`None` = unbounded) of an integral
/// decimal-tower range; `None` for every other range.
fn integral_interval(range: &DRange) -> Option<(Option<i128>, Option<i128>)> {
    match range {
        DRange::Named(datatype)
            if datatype.part == Partition::Numeric && datatype.integral =>
            Some((datatype.min, datatype.max)),
        DRange::Num(range) if range.integral => {
            let lo = match &range.min {
                None => None,
                Some((bound, inclusive)) => {
                    let mut value = div_ceil_rat(bound)?;
                    if !inclusive && Rat::from_int(value) == *bound {
                        value = value.checked_add(1)?;
                    }
                    Some(value)
                }
            };
            let hi = match &range.max {
                None => None,
                Some((bound, inclusive)) => {
                    let mut value = div_floor_rat(bound)?;
                    if !inclusive && Rat::from_int(value) == *bound {
                        value = value.checked_sub(1)?;
                    }
                    Some(value)
                }
            };
            Some((lo, hi))
        }
        _ => None,
    }
}

/// The integers of `outer` outside every interval of `parts`, when that set
/// is finite with at most `cap` elements (sorted); `None` otherwise.
fn integral_difference(
    outer: (Option<i128>, Option<i128>),
    parts: &[(Option<i128>, Option<i128>)],
    cap: usize,
) -> Option<Vec<i128>> {
    // Sort the parts by lower end and sweep the outer interval.
    let mut parts: Vec<_> = parts.iter().copied()
        .filter(|(lo, hi)| match (lo, hi) { (Some(lo), Some(hi)) => lo <= hi, _ => true })
        .collect();
    parts.sort_by(|a, b| match (a.0, b.0) {
        (None, None) => std::cmp::Ordering::Equal,
        (None, _) => std::cmp::Ordering::Less,
        (_, None) => std::cmp::Ordering::Greater,
        (Some(x), Some(y)) => x.cmp(&y),
    });
    let mut missing: Vec<i128> = Vec::new();
    // `cursor` = smallest outer integer not yet covered (None = -infinity).
    let mut cursor: Option<i128> = outer.0;
    let mut push_range = |from: Option<i128>, to: Option<i128>, missing: &mut Vec<i128>| -> Option<()> {
        // integers in [from, to]; unbounded ends make the difference infinite
        let (from, to) = (from?, to?);
        if from > to {
            return Some(());
        }
        let width = to.checked_sub(from)?;
        if width >= cap as i128 || missing.len() + (width as usize) + 1 > cap {
            return None;
        }
        missing.extend(from..=to);
        Some(())
    };
    for (lo, hi) in parts {
        // gap [cursor, lo-1]
        match lo {
            None => {}
            Some(lo) => {
                if cursor.is_none_or(|c| c < lo) {
                    let gap_end = lo.checked_sub(1)?;
                    let gap_end = match outer.1 { Some(top) => gap_end.min(top), None => gap_end };
                    if cursor.is_none_or(|c| c <= gap_end) {
                        push_range(cursor, Some(gap_end), &mut missing)?;
                    }
                }
            }
        }
        cursor = match hi {
            None => return Some(missing), // covered to +infinity
            Some(hi) => {
                if outer.1.is_some_and(|top| hi >= top) {
                    return Some(missing);
                }
                let next = hi.checked_add(1)?;
                Some(match cursor { Some(c) => c.max(next), None => next })
            }
        };
        if let (Some(c), Some(top)) = (cursor, outer.1) {
            if c > top {
                return Some(missing);
            }
        }
    }
    // tail [cursor, outer.hi]
    if let (Some(c), Some(top)) = (cursor, outer.1) {
        if c > top {
            return Some(missing);
        }
    }
    push_range(cursor, outer.1, &mut missing)?;
    Some(missing)
}

/// Above this many value concepts the value relations are emitted in the
/// linear form of [`linear_value_relation_clauses`] instead of pairwise. Both
/// forms have the same models over the source vocabulary (docs/DATATYPES.md,
/// "Exact data values without a literal cap"), so the limit is a performance
/// knob only; at or below it the output is the pairwise form unchanged.
const PAIRWISE_VALUE_LIMIT: usize = 128;

/// The finite cover of a range, as glued literals: the members of a
/// `DataOneOf`, or an enumerated finite range of at most `cap` values.
fn range_cover(an: &str, ar: &DRange, cap: usize) -> Option<Vec<String>> {
    let cover: Option<Vec<String>> = match ar {
        DRange::OneOf(_) => {
            let text = an.strip_prefix("__dt__c__").unwrap_or("");
            let mut p = Parser::new(text);
            match p.parse() {
                Ok(Node::List("DataOneOf", args)) => glued_atoms(&args),
                _ => None,
            }
        }
        _ => enumerate_range(ar, cap),
    };
    cover.filter(|vals| vals.len() <= cap || matches!(ar, DRange::OneOf(_)))
}

/// Identity key of a value: for two values that are not opaque,
/// `val_eq` is `Some(true)` exactly when their keys are equal and
/// `Some(false)` otherwise. `None` for an opaque value, whose relation to
/// every other value is undecided (`val_eq` returns `None`), except to the
/// identical token, which is the same value concept.
pub(super) fn value_key(value: &Val) -> Option<String> {
    match value {
        Val::Opaque(_) => None,
        // `Val` derives `PartialEq` and `Debug` over the same fields, and
        // `val_eq` compares two values of one variant with `==` and values
        // of two variants as distinct (all non-opaque variants lie in
        // pairwise different partitions).
        other => Some(format!("{other:?}")),
    }
}

/// Pre-indexed view of a `DRange` so `OneOf` membership checks run in O(1)
/// instead of O(|OneOf|) when classifying large `DataOneOf` vocabularies.
enum IndexedRange<'a> {
    Direct(&'a DRange),
    OneOf {
        keys: crate::fxhash::FxHashSet<String>,
        opaque: crate::fxhash::FxHashSet<String>,
        empty: bool,
    },
    Union(Vec<IndexedRange<'a>>),
    Intersection(Vec<IndexedRange<'a>>),
    Complement(Box<IndexedRange<'a>>),
}

impl<'a> IndexedRange<'a> {
    fn from_range(d: &'a DRange) -> Self {
        match d {
            DRange::OneOf(vals) => {
                let mut keys = crate::fxhash::FxHashSet::default();
                let mut opaque = crate::fxhash::FxHashSet::default();
                for v in vals {
                    match value_key(v) {
                        Some(k) => {
                            keys.insert(k);
                        }
                        None => {
                            if let Val::Opaque(tok) = v {
                                opaque.insert(tok.clone());
                            }
                        }
                    }
                }
                Self::OneOf {
                    keys,
                    opaque,
                    empty: vals.is_empty(),
                }
            }
            DRange::Union(members) => {
                Self::Union(members.iter().map(Self::from_range).collect())
            }
            DRange::Intersection(members) => {
                Self::Intersection(members.iter().map(Self::from_range).collect())
            }
            DRange::Complement(inner) => Self::Complement(Box::new(Self::from_range(inner))),
            other => Self::Direct(other),
        }
    }

    fn contains(&self, v: &Val, v_key: Option<&str>) -> Option<bool> {
        match self {
            Self::Direct(d) => val_in_range(v, d),
            Self::OneOf {
                keys,
                opaque,
                empty,
            } => {
                if *empty {
                    return Some(false);
                }
                if let Some(k) = v_key {
                    if keys.contains(k) {
                        Some(true)
                    } else if !opaque.is_empty() {
                        None
                    } else {
                        Some(false)
                    }
                } else if let Val::Opaque(tok) = v {
                    if opaque.contains(tok.as_str()) {
                        Some(true)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Self::Union(members) => {
                let mut unknown = false;
                for m in members {
                    match m.contains(v, v_key) {
                        Some(true) => return Some(true),
                        Some(false) => {}
                        None => unknown = true,
                    }
                }
                if unknown { None } else { Some(false) }
            }
            Self::Intersection(members) => {
                let mut unknown = false;
                for m in members {
                    match m.contains(v, v_key) {
                        Some(false) => return Some(false),
                        Some(true) => {}
                        None => unknown = true,
                    }
                }
                if unknown { None } else { Some(true) }
            }
            Self::Complement(inner) => inner.contains(v, v_key).map(|b| !b),
        }
    }
}

fn value_fully_decided_indexed(
    value: &Val,
    v_key: Option<&str>,
    ranges: &[IndexedRange<'_>],
    undecided: &[&Val],
) -> bool {
    v_key.is_some()
        && ranges.iter().all(|range| range.contains(value, v_key).is_some())
        && undecided.iter().all(|other| val_eq(value, other).is_some())
}

/// A value whose identity (`value_key`), whose membership in each of
/// `ranges`, and whose relation to every other value of the vocabulary are
/// decided: the hypothesis `fullyDecided` of
/// `DataValueSingletonElision.lean`. Between two keyed values `val_eq` is
/// always decided, so only the values without a key (`undecided`, the
/// opaque ones) need a comparison; one that `val_eq` cannot separate from
/// `value` keeps its singleton clause (`opaque_merge.ofn`).
fn value_fully_decided<'a>(
    value: &Val,
    mut ranges: impl Iterator<Item = &'a DRange>,
    undecided: &[&Val],
) -> bool {
    value_key(value).is_some()
        && ranges.all(|range| val_in_range(value, range).is_some())
        && undecided.iter().all(|other| val_eq(value, other).is_some())
}

/// Helper concept names of the linear form. They are data-sorted (every
/// one is implied only by value concepts) and are read by no decider.
pub(crate) const VALUE_AUX_PREFIX: &str = "__dt__aux__";

pub(crate) fn is_value_aux_name(name: &str) -> bool {
    name.starts_with(VALUE_AUX_PREFIX)
}

/// `(position, digit)` of an index helper `__dt__aux__digit__<position>__<digit>`.
pub(crate) fn value_aux_digit(name: &str) -> Option<(u32, u32)> {
    let rest = name.strip_prefix(VALUE_AUX_PREFIX)?.strip_prefix("digit__")?;
    let (position, digit) = rest.split_once("__")?;
    Some((position.parse().ok()?, digit.parse().ok()?))
}

/// Identity key of a value concept on the bridge's exact fragment: for two
/// names with a key, `bridge_exact_value_equal` is `Some(key₁ == key₂)`.
/// `None` where that relation can be undecided.
pub(crate) fn bridge_value_identity_key(name: &str) -> Option<String> {
    if !bridge_tbox_atomic_name(name) {
        return None;
    }
    let literal = name.strip_prefix("__dt__val__")?;
    let (value, datatype) = parse_literal(literal)?;
    let builtin = datatype.as_deref().and_then(builtin_datatype_key);
    let decided = match (&value, builtin) {
        (
            Val::Float32(_)
                | Val::Float64(_)
                | Val::Num(_)
                | Val::DateTime(_)
                | Val::Uri(_)
                | Val::Xml(_)
                | Val::HexBinary(_)
                | Val::Base64Binary(_),
            _,
        ) => true,
        (Val::Bool(_), Some("boolean")) => true,
        (Val::Str(_, None), Some("string" | "normalizedString" | "token" | "language" | "Name" | "NCName" | "NMTOKEN" | "rdf:PlainLiteral")) => true,
        (Val::Str(_, None), None) => datatype.is_none(),
        (Val::Str(_, Some(lang)), None) => datatype.is_none() && !lang.is_empty(),
        (Val::Str(_, Some(lang)), Some("rdf:PlainLiteral")) => !lang.is_empty(),
        _ => false,
    };
    decided.then(|| value_key(&value)).flatten()
}

/// The value relations of a large vocabulary in O(n log n + p * r) clauses
/// (n values, p membership profiles, r ranges) instead of O(n^2 + n * r):
///
/// - values with one identity key are made equivalent through the first
///   of them (a star instead of every pair);
/// - distinct identities are made disjoint through a binary index: identity
///   class `i` implies `__dt__aux__bit__k__b` for every bit position `k`,
///   `b` the k-th bit of `i`, and the two concepts of a position are
///   disjoint, so two distinct classes clash on one node;
/// - the values with one membership vector over the ranges imply one
///   profile concept, which carries the membership clauses for them.
///
/// Every helper is interpreted as the union of the values that imply it,
/// which turns a model of the pairwise form into a model of this one; this
/// form entails every pairwise clause, so the converse holds trivially.
/// Covers and range relations are the same as in the pairwise form.
fn emit_ieee_chain_clauses(
    out: &mut Vec<DLClause>,
    chains: &[ieee_thresholds::IeeeThresholdChain],
) {
    for chain in chains {
        for (_, canonical, aliases) in &chain.levels {
            for alias in aliases {
                out.push(clause([cx(alias)], [cx(canonical)]));
                out.push(clause([cx(canonical)], [cx(alias)]));
            }
        }
        for i in 0..chain.levels.len().saturating_sub(1) {
            out.push(clause([cx(&chain.levels[i + 1].1)], [cx(&chain.levels[i].1)]));
        }
        if let Some(full0) = chain.full_names.first() {
            for other_full in &chain.full_names[1..] {
                out.push(clause([cx(other_full)], [cx(full0)]));
                out.push(clause([cx(full0)], [cx(other_full)]));
            }
            let t0 = &chain.levels[0].1;
            out.push(clause([cx(t0)], [cx(full0)]));
            out.push(clause([cx(full0)], [cx(t0), cx(&chain.nan_name)]));
        }
    }
    // Distinct IEEE widths (`Float32` vs `Float64`) are pairwise disjoint via
    // their topmost chain concepts (`O(1)` instead of `O(m1 * m2)`).
    for (i, left) in chains.iter().enumerate() {
        for right in &chains[i + 1..] {
            out.push(clause([cx(&left.top_name), cx(&right.top_name)], []));
        }
    }
}

fn emit_value_vs_ieee_chain(
    out: &mut Vec<DLClause>,
    val_name: &str,
    val: &Val,
    chain: &ieee_thresholds::IeeeThresholdChain,
) {
    if val_partition(val) == Some(chain.part) {
        match chain.full.value_bits(val) {
            Some((_, true)) => {
                if let Some(full0) = chain.full_names.first() {
                    out.push(clause([cx(val_name)], [cx(full0)]));
                }
                out.push(clause([cx(val_name), cx(&chain.levels[0].1)], []));
                return;
            }
            Some((bits, false)) => {
                let rank = FloatRange::rank(bits, chain.part);
                let pos = chain.levels.partition_point(|&(lo, _, _)| lo <= rank);
                if pos == 0 {
                    out.push(clause([cx(val_name), cx(&chain.levels[0].1)], []));
                } else {
                    let p = pos - 1;
                    out.push(clause([cx(val_name)], [cx(&chain.levels[p].1)]));
                    if p + 1 < chain.levels.len() {
                        out.push(clause([cx(val_name), cx(&chain.levels[p + 1].1)], []));
                    }
                }
                return;
            }
            None => {}
        }
    } else {
        let top_r = chain.top_drange();
        if val_in_range(val, &top_r) == Some(false) {
            out.push(clause([cx(val_name), cx(&chain.top_name)], []));
            return;
        }
    }
    // Fallback for undecided / partially overlapping cases.
    for (_, canonical, _) in &chain.levels {
        if let Some(DtEntry::Range(_, r)) = classify_name(canonical) {
            match val_in_range(val, &r) {
                Some(true) => out.push(clause([cx(val_name)], [cx(canonical)])),
                Some(false) => out.push(clause([cx(val_name), cx(canonical)], [])),
                None => {}
            }
        }
    }
    if let Some(full0) = chain.full_names.first() {
        if let Some(DtEntry::Range(_, r)) = classify_name(full0) {
            match val_in_range(val, &r) {
                Some(true) => out.push(clause([cx(val_name)], [cx(full0)])),
                Some(false) => out.push(clause([cx(val_name), cx(full0)], [])),
                None => {}
            }
        }
    }
}

fn emit_other_range_vs_ieee_chain(
    out: &mut Vec<DLClause>,
    other_name: &str,
    other_r: &DRange,
    chain: &ieee_thresholds::IeeeThresholdChain,
) {
    let top_r = chain.top_drange();
    if range_disjoint(&top_r, other_r) == Some(true) {
        out.push(clause([cx(&chain.top_name), cx(other_name)], []));
        return;
    }
    if range_subsumed(&top_r, other_r) == Some(true)
        && range_subsumed(other_r, &top_r) != Some(true)
        && range_disjoint(other_r, &top_r) != Some(true)
    {
        out.push(clause([cx(&chain.top_name)], [cx(other_name)]));
        return;
    }
    for (_, canonical, _) in &chain.levels {
        if let Some(DtEntry::Range(_, r)) = classify_name(canonical) {
            if range_subsumed(&r, other_r) == Some(true) {
                out.push(clause([cx(canonical)], [cx(other_name)]));
            }
            if range_subsumed(other_r, &r) == Some(true) {
                out.push(clause([cx(other_name)], [cx(canonical)]));
            }
            if range_disjoint(&r, other_r) == Some(true) {
                out.push(clause([cx(canonical), cx(other_name)], []));
            }
        }
    }
    if let Some(full0) = chain.full_names.first() {
        if let Some(DtEntry::Range(_, r)) = classify_name(full0) {
            if range_subsumed(&r, other_r) == Some(true) {
                out.push(clause([cx(full0)], [cx(other_name)]));
            }
            if range_subsumed(other_r, &r) == Some(true) {
                out.push(clause([cx(other_name)], [cx(full0)]));
            }
            if range_disjoint(&r, other_r) == Some(true) {
                out.push(clause([cx(full0), cx(other_name)], []));
            }
        }
    }
}

fn linear_value_relation_clauses(
    entries: &[DtEntry],
    cap: usize,
    mode: SingletonMode,
    ieee_chains: &[ieee_thresholds::IeeeThresholdChain],
    covered_bodies: &BTreeSet<&str>,
) -> Vec<DLClause> {
    use std::collections::{BTreeMap, HashMap};
    let mut out: Vec<DLClause> = Vec::new();
    let in_chain = |name: &str| ieee_chains.iter().any(|c| c.contains_name(name));
    emit_ieee_chain_clauses(&mut out, ieee_chains);
    let ranges: Vec<(&str, &DRange)> = entries.iter().filter_map(|e| match e {
        DtEntry::Range(n, r) => Some((n.as_str(), r)),
        _ => None,
    }).collect();
    let non_chain_ranges: Vec<(&str, &DRange)> = ranges
        .iter()
        .copied()
        .filter(|(n, _)| !in_chain(n))
        .collect();
    // Range relations and covers, as in the pairwise form (with IEEE chains
    // handled in linear time via their Hasse chains and topmost representatives).
    let mut cover_values: BTreeSet<String> = BTreeSet::new();
    for (i, (an, ar)) in non_chain_ranges.iter().enumerate() {
        for (bn, br) in non_chain_ranges.iter().skip(i + 1) {
            if range_subsumed(ar, br) == Some(true) {
                out.push(clause([cx(an)], [cx(bn)]));
            }
            if range_subsumed(br, ar) == Some(true) {
                out.push(clause([cx(bn)], [cx(an)]));
            }
            if range_disjoint(ar, br) == Some(true) {
                out.push(clause([cx(an), cx(bn)], []));
            }
        }
        for chain in ieee_chains {
            emit_other_range_vs_ieee_chain(&mut out, an, ar, chain);
        }
    }
    for (an, ar) in &ranges {
        if covered_bodies.contains(*an) {
            continue;
        }
        if let Some(vals) = range_cover(an, ar, cap) {
            let head: Vec<Atom> = vals.iter().map(|lit| {
                let vn = format!("__dt__val__{}", lit);
                cover_values.insert(vn.clone());
                cx(&vn)
            }).collect();
            out.push(clause([cx(an)], head));
        }
    }
    // Every value: the source vocabulary's and the covers' fresh ones.
    let mut values: Vec<(String, Val)> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for e in entries {
        if let DtEntry::Value(n, v) = e {
            if seen.insert(n.clone()) {
                values.push((n.clone(), v.clone()));
            }
        }
    }
    for n in &cover_values {
        if seen.contains(n) {
            continue;
        }
        if let Some(DtEntry::Value(n, v)) = classify_name(n) {
            seen.insert(n.clone());
            values.push((n, v));
        }
    }
    let indexed_ranges: Vec<IndexedRange<'_>> = ranges
        .iter()
        .map(|(_, r)| IndexedRange::from_range(r))
        .collect();
    let non_chain_positions: Vec<usize> = ranges
        .iter()
        .enumerate()
        .filter_map(|(idx, (n, _))| (!in_chain(n)).then_some(idx))
        .collect();
    let value_keys: Vec<Option<String>> = values.iter().map(|(_, v)| value_key(v)).collect();
    let undecided: Vec<&Val> = values
        .iter()
        .zip(&value_keys)
        .filter_map(|((_, v), k)| k.is_none().then_some(v))
        .collect();
    let undecided_np: Vec<&Val> = values
        .iter()
        .zip(&value_keys)
        .filter_map(|((n, v), k)| {
            (k.is_none() && !is_data_property_probe_value(n)).then_some(v)
        })
        .collect();
    let mut budget = LOCAL_SINGLETON_LIMIT;
    for ((n, v), k) in values.iter().zip(&value_keys) {
        let keep = matches!(mode, SingletonMode::Keep);
        let decided = !keep
            && value_fully_decided_indexed(v, k.as_deref(), &indexed_ranges, &undecided);
        let local = !keep
            && (decided
                || value_fully_decided_indexed(v, k.as_deref(), &indexed_ranges, &undecided_np));
        push_singleton(&mut out, n, decided, local, mode, &mut budget);
    }
    // Identity classes.
    let mut class_of_key: HashMap<String, usize> = HashMap::new();
    let mut representatives: Vec<&str> = Vec::new();
    for ((n, _), k) in values.iter().zip(&value_keys) {
        let Some(key) = k.as_ref() else { continue };
        match class_of_key.get(key) {
            Some(&class) => {
                let rep = representatives[class];
                out.push(clause([cx(n)], [cx(rep)]));
                out.push(clause([cx(rep)], [cx(n)]));
            }
            None => {
                class_of_key.insert(key.clone(), representatives.len());
                representatives.push(n.as_str());
            }
        }
    }
    let classes = representatives.len();
    if classes > 1 {
        // Binary digits: class `i` implies digit `(i >> p) & 1` at every
        // position `p < ⌈log₂ classes⌉`, and the two digits of a position are
        // disjoint. A larger base needs fewer labels per node but one clash
        // rule per pair of digits, which costs the native bridge more rule
        // applications per value node (measured on ore_ont_4572).
        let positions = (usize::BITS - (classes - 1).leading_zeros()) as usize;
        let digit = |position: usize, value: usize| format!("{VALUE_AUX_PREFIX}digit__{position}__{value}");
        for position in 0..positions {
            out.push(clause([cx(&digit(position, 0)), cx(&digit(position, 1))], []));
        }
        for (index, rep) in representatives.iter().enumerate() {
            for position in 0..positions {
                out.push(clause([cx(rep)], [cx(&digit(position, (index >> position) & 1))]));
            }
        }
    }
    // Membership profiles (over non-chain ranges; IEEE chains use O(1)
    // binary-search placement per value).
    if !ieee_chains.is_empty() {
        for (n, v) in &values {
            for chain in ieee_chains {
                emit_value_vs_ieee_chain(&mut out, n, v, chain);
            }
        }
    }
    let mut profiles: BTreeMap<Vec<Option<bool>>, Vec<&str>> = BTreeMap::new();
    for ((n, v), k) in values.iter().zip(&value_keys) {
        let profile: Vec<Option<bool>> = non_chain_positions
            .iter()
            .map(|&idx| indexed_ranges[idx].contains(v, k.as_deref()))
            .collect();
        if profile.iter().all(Option::is_none) {
            continue;
        }
        profiles.entry(profile).or_default().push(n.as_str());
    }
    for (index, (profile, members)) in profiles.iter().enumerate() {
        let carrier = if members.len() == 1 {
            members[0].to_string()
        } else {
            let name = format!("{VALUE_AUX_PREFIX}profile__{index}");
            for member in members {
                out.push(clause([cx(member)], [cx(&name)]));
            }
            name
        };
        for ((rn, _), member) in non_chain_ranges.iter().zip(profile) {
            match member {
                Some(true) => out.push(clause([cx(&carrier)], [cx(rn)])),
                Some(false) => out.push(clause([cx(&carrier), cx(rn)], [])),
                None => {}
            }
        }
    }
    out
}

/// The union covers, complement excluded middles and integral cell covers,
/// as emitted after the relation clauses of the pairwise form.
fn append_structure_clauses(
    out: &mut Vec<DLClause>,
    unions: &[(String, Vec<String>)],
    complements: &[(String, String)],
    cell_covers: &[(String, Vec<String>)],
) {
    for (union, members) in unions {
        out.push(clause([cx(union)], members.iter().map(|member| cx(member)).collect::<Vec<_>>()));
    }
    for (complement, operand) in complements {
        out.push(clause([], [cx(complement), cx(operand)]));
    }
    for (range, heads) in cell_covers {
        out.push(clause([cx(range)], heads.iter().map(|head| cx(head)).collect::<Vec<_>>()));
    }
}

/// The datatype-relation clauses for the `__dt__` concepts in `names`
/// (collected from the clause set). Every emitted clause is justified by the
/// OWL 2 datatype map; unknown relations emit nothing. `cap` bounds the
/// finite-cover enumeration width.
pub fn datatype_relation_clauses(names: &BTreeSet<String>, cap: usize) -> Vec<DLClause> {
    datatype_relation_clauses_grouped(names, cap, None)
}

/// Role groups of a clause set for the finite-difference covers: one set of
/// `__dt__` names per connected component of roles, where the roles of every
/// clause deriving a role atom (inclusions, inverses, chains, transitivity,
/// symmetry, role assertions) are connected. A name is in
/// a group when a clause places it on the target of a role atom of that
/// group. A datatype atom on a term that no role atom of its clause reaches
/// (outside the role-free relation clauses) joins every group.
pub fn datatype_role_groups(clauses: &[DLClause]) -> Vec<BTreeSet<String>> {
    datatype_role_groups_linked(clauses, &[])
}

/// As [`datatype_role_groups`], additionally connecting each listed role set
/// (RBox inclusions, inverses and chains carried outside the clause stream).
pub fn datatype_role_groups_linked(clauses: &[DLClause], linked: &[Vec<String>]) -> Vec<BTreeSet<String>> {
    use std::collections::BTreeMap;
    let mut parent: BTreeMap<String, String> = BTreeMap::new();
    fn find(parent: &mut BTreeMap<String, String>, role: &str) -> String {
        let mut current = role.to_string();
        loop {
            let next = parent.get(&current).cloned().unwrap_or_else(|| current.clone());
            if next == current { break; }
            current = next;
        }
        parent.insert(role.to_string(), current.clone());
        current
    }
    for roles in linked {
        for window in roles.windows(2) {
            let (a, b) = (find(&mut parent, &window[0]), find(&mut parent, &window[1]));
            if a != b { parent.insert(a, b); }
        }
    }
    let mut placements: Vec<(String, String)> = Vec::new();
    let mut universal: BTreeSet<String> = BTreeSet::new();
    // A Skolem successor `f(x)` is placed by role atoms of other clauses
    // (`A(x) -> r(x, f(x))` and `A(x) -> D(f(x))`): collect its roles first.
    fn skolem_name(term: &Term) -> Option<&str> {
        match term {
            Term::Fun(name, _) | Term::Aux(name, _) => Some(name.as_str()),
            _ => None,
        }
    }
    let mut skolem_roles: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for clause in clauses {
        for atom in clause.body.iter().chain(clause.head.iter()) {
            if let Atom::Role(role, _, target) = atom {
                if let Some(name) = skolem_name(target) {
                    skolem_roles.entry(name.to_string()).or_default().insert(role.clone());
                }
            }
        }
    }
    for clause in clauses {
        let atoms: Vec<&Atom> = clause.body.iter().chain(clause.head.iter()).collect();
        let roles: Vec<(&String, &Term)> = atoms.iter().filter_map(|atom| match atom {
            Atom::Role(role, _, target) => Some((role, target)),
            _ => None,
        }).collect();
        let pure = atoms.iter().all(|atom| match atom {
            Atom::Concept(name, _) => name.starts_with("__dt__"),
            Atom::Eq(..) => true,
            Atom::Role(..) => false,
        });
        // Only a clause that derives a role edge (inclusion, inverse, chain,
        // transitivity, symmetry) lets an edge of one role be an edge of
        // another; roles that merely co-occur in a body stay separate.
        if clause.head.iter().any(|atom| matches!(atom, Atom::Role(..))) {
            for window in roles.windows(2) {
                let (a, b) = (find(&mut parent, window[0].0), find(&mut parent, window[1].0));
                if a != b { parent.insert(a, b); }
            }
        }
        for (role, _) in &roles {
            find(&mut parent, role);
        }
        if pure {
            continue;
        }
        for atom in &atoms {
            let Atom::Concept(name, term) = atom else { continue };
            if !name.starts_with("__dt__") { continue; }
            let mut placed = false;
            for (role, target) in &roles {
                if *target == term {
                    placements.push((name.clone(), (*role).clone()));
                    placed = true;
                }
            }
            if !placed {
                if let Some(roles) = skolem_name(term).and_then(|name| skolem_roles.get(name)) {
                    for role in roles {
                        placements.push((name.clone(), role.clone()));
                    }
                    placed = !roles.is_empty();
                }
            }
            if !placed {
                universal.insert(name.clone());
            }
        }
    }
    let mut groups: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, role) in placements {
        let root = find(&mut parent, &role);
        groups.entry(root).or_default().insert(name);
    }
    let mut out: Vec<BTreeSet<String>> = groups.into_values().collect();
    if out.is_empty() && !universal.is_empty() {
        out.push(BTreeSet::new());
    }
    for group in &mut out {
        group.extend(universal.iter().cloned());
    }
    out
}

/// As [`datatype_relation_clauses`]; with `groups`, a finite-difference cover
/// for a range `A` is built per role group from the parts in that group
/// (`None` = one group holding every name). A data node is reached only
/// through role atoms of its group, and every non-relation clause reading a
/// datatype atom on that node is guarded by such a role atom, so only ranges
/// of the node's group can occur in a body that tests the node.
pub fn datatype_relation_clauses_grouped(
    names: &BTreeSet<String>,
    cap: usize,
    groups: Option<&[BTreeSet<String>]>,
) -> Vec<DLClause> {
    datatype_relation_clauses_with(names, cap, groups, false)
}

/// As [`datatype_relation_clauses_grouped`]. With `elide_singletons`, the
/// value singleton clause is left out for every value whose identity and
/// whose membership in every range of the vocabulary are decided. The caller
/// sets it only when no construct can force two data successors of one
/// element to be distinct and no key or rule compares values
/// (`literal_profiles::distinct_data_successors_forced`); the exactness
/// argument is in docs/DATATYPES.md, "Exact data values without a literal
/// cap".
pub fn datatype_relation_clauses_with(
    names: &BTreeSet<String>,
    cap: usize,
    groups: Option<&[BTreeSet<String>]>,
    elide_singletons: bool,
) -> Vec<DLClause> {
    datatype_relation_clauses_mode(
        names, cap, groups, if elide_singletons { SingletonMode::Elide(&[]) } else { SingletonMode::Keep })
}

/// As [`datatype_relation_clauses_with`], with the singleton clauses
/// written as `mode` says.
pub fn datatype_relation_clauses_mode(
    names: &BTreeSet<String>,
    cap: usize,
    groups: Option<&[BTreeSet<String>]>,
    mode: SingletonMode,
) -> Vec<DLClause> {
    // Boolean structure (`DataUnionOf`, `DataComplementOf`,
    // `DataIntersectionOf`): the operands join the vocabulary and the role
    // groups of the structured name, closed transitively; ordered cells
    // join the groups that need them (`vocabulary::expand`). Inputs without
    // structure or cells keep the original vocabulary and order.
    let vocabulary = vocabulary::expand(names, groups);
    let (cell_covers, _) = integral_cells_for_vocabulary(&vocabulary);
    datatype_relation_clauses_prepared(&vocabulary, &cell_covers, cap, mode)
}

/// As [`datatype_relation_clauses_mode`], reusing an already-expanded
/// `DataVocabulary` and its integral cell covers so the frontend can check
/// exhaustion and count bounds on the exact same cell vocabulary.
pub(crate) fn datatype_relation_clauses_prepared(
    vocabulary: &vocabulary::DataVocabulary,
    cell_covers: &[(String, Vec<String>)],
    cap: usize,
    mode: SingletonMode,
) -> Vec<DLClause> {
    let unions = &vocabulary.unions;
    let complements = &vocabulary.complements;
    let names: &BTreeSet<String> = &vocabulary.names;
    // Integral cells. Within one role group, the integral ranges cut the
    // integer line into elementary segments ("cells") on which every range of
    // the group is constant. Each range `A` is covered exactly by its cells:
    // `A(x) → C1(x) ∨ … ∨ Cm(x)`. A cell is named by an equal existing range,
    // by its integer value when it is a single point, and otherwise by the
    // integer facet interval it denotes; the ordinary relation clauses below
    // then relate every cell to every range. With these covers every
    // admissible label of a data node contains a cell, and a cell decides
    // membership in every range of its group, so pairwise clauses can no
    // longer admit a label with no realizing value (e.g. two distinct
    // non-positive natural numbers, or `[8,99]` outside both `<=24` and `>24`).
    let mut with_cells: BTreeSet<String> = BTreeSet::new();
    let names = if cell_covers.is_empty() {
        names
    } else {
        with_cells = names.clone();
        for (_, heads) in cell_covers {
            with_cells.extend(heads.iter().cloned());
        }
        &with_cells
    };
    let ieee_chains: Vec<ieee_thresholds::IeeeThresholdChain> = vocabulary
        .ieee_chained_partitions
        .iter()
        .filter_map(|&part| ieee_thresholds::detect_chain(part, names))
        .collect();
    let covered_bodies: BTreeSet<&str> = cell_covers.iter().map(|(b, _)| b.as_str()).collect();
    let entries: Vec<DtEntry> = names.iter().filter_map(|n| classify_name(n)).collect();
    // Include explicit `DataOneOf` cover widths in the value count so a large
    // `DataOneOf(v1..vN)` (`N > PAIRWISE_VALUE_LIMIT`) routes directly to the
    // O(N log N) linear value encoding instead of expanding N*(N-1)/2 pairwise
    // clauses in the fresh-cover loop below.
    let value_count: usize = entries.iter().fold(0usize, |acc, e| match e {
        DtEntry::Value(..) => acc.saturating_add(1),
        DtEntry::Range(_, DRange::OneOf(vals)) => acc.saturating_add(vals.len()),
        DtEntry::Range(..) => acc,
    });
    if value_count > PAIRWISE_VALUE_LIMIT {
        let mut out = linear_value_relation_clauses(&entries, cap, mode, &ieee_chains, &covered_bodies);
        append_structure_clauses(&mut out, unions, complements, cell_covers);
        out.extend(vocabulary.extra.iter().cloned());
        return out;
    }
    let mut out: Vec<DLClause> = Vec::new();
    let in_chain = |name: &str| ieee_chains.iter().any(|c| c.contains_name(name));
    emit_ieee_chain_clauses(&mut out, &ieee_chains);
    let mut new_val_names: BTreeSet<String> = BTreeSet::new();
    // every value concept is a singleton (a data node IS its value)
    let range_list: Vec<&DRange> = entries.iter().filter_map(|e| match e {
        DtEntry::Range(_, r) => Some(r),
        _ => None,
    }).collect();
    // Cover values are enumerated from decided ranges and always carry a
    // key, so the source entries hold every value without one.
    let undecided: Vec<&Val> = entries.iter().filter_map(|e| match e {
        DtEntry::Value(_, v) if value_key(v).is_none() => Some(v),
        _ => None,
    }).collect();
    let undecided_np: Vec<&Val> = entries.iter().filter_map(|e| match e {
        DtEntry::Value(n, v) if value_key(v).is_none() && !is_data_property_probe_value(n) => Some(v),
        _ => None,
    }).collect();
    let decided = |v: &Val| !matches!(mode, SingletonMode::Keep)
        && value_fully_decided(v, range_list.iter().copied(), &undecided);
    let local = |v: &Val| !matches!(mode, SingletonMode::Keep)
        && value_fully_decided(v, range_list.iter().copied(), &undecided_np);
    let mut budget = LOCAL_SINGLETON_LIMIT;
    for e in &entries {
        if let DtEntry::Value(an, av) = e {
            push_singleton(&mut out, an, decided(av), local(av), mode, &mut budget);
            for chain in &ieee_chains {
                emit_value_vs_ieee_chain(&mut out, an, av, chain);
            }
        }
    }
    for (i, a) in entries.iter().enumerate() {
        match a {
            DtEntry::Value(an, av) => {
                for b in entries.iter().skip(i + 1) {
                    match b {
                        DtEntry::Value(bn, bv) => match val_eq(av, bv) {
                            Some(true) => {
                                out.push(clause([cx(an)], [cx(bn)]));
                                out.push(clause([cx(bn)], [cx(an)]));
                            }
                            Some(false) => {
                                // one data node carries one value
                                out.push(clause([cx(an), cx(bn)], []));
                            }
                            None => {}
                        },
                        DtEntry::Range(bn, br) => {
                            if in_chain(bn) {
                                continue;
                            }
                            match val_in_range(av, br) {
                                Some(true) => out.push(clause([cx(an)], [cx(bn)])),
                                Some(false) => out.push(clause([cx(an), cx(bn)], [])),
                                None => {}
                            }
                        }
                    }
                }
            }
            DtEntry::Range(an, ar) => {
                let a_in_chain = in_chain(an);
                if !a_in_chain {
                    for chain in &ieee_chains {
                        emit_other_range_vs_ieee_chain(&mut out, an, ar, chain);
                    }
                    for b in entries.iter().skip(i + 1) {
                        match b {
                            DtEntry::Value(bn, bv) => match val_in_range(bv, ar) {
                                Some(true) => out.push(clause([cx(bn)], [cx(an)])),
                                Some(false) => out.push(clause([cx(an), cx(bn)], [])),
                                None => {}
                            },
                            DtEntry::Range(bn, br) => {
                                if in_chain(bn) {
                                    continue;
                                }
                                match range_subsumed(ar, br) {
                                    Some(true) => out.push(clause([cx(an)], [cx(bn)])),
                                    _ => {}
                                }
                                match range_subsumed(br, ar) {
                                    Some(true) => out.push(clause([cx(bn)], [cx(an)])),
                                    _ => {}
                                }
                                if range_disjoint(ar, br) == Some(true) {
                                    out.push(clause([cx(an), cx(bn)], []));
                                }
                            }
                        }
                    }
                }
                // finite cover: __dt__D(x) → ⋁ __dt__val__vi(x); empty cover
                // means the range is empty (→ ⊥), small covers enable
                // finite-range counting via the value disjointness above.
                if covered_bodies.contains(an.as_str()) {
                    continue;
                }
                let cover: Option<Vec<String>> = match ar {
                    DRange::OneOf(_) => {
                        // enumerate via the original serialised literals
                        let text = an.strip_prefix("__dt__c__").unwrap_or("");
                        let mut p = Parser::new(text);
                        match p.parse() {
                            Ok(Node::List("DataOneOf", args)) => glued_atoms(&args),
                            _ => None,
                        }
                    }
                    _ => enumerate_range(ar, cap),
                };
                if let Some(vals) = cover {
                    // Explicit enumerations already occur in full in the input.
                    // The cap limits synthesized interval enumeration, not the
                    // semantics of an explicitly listed finite value space.
                    if vals.len() <= cap || matches!(ar, DRange::OneOf(_)) {
                        let head: Vec<Atom> = vals
                            .iter()
                            .map(|lit| {
                                let vn = format!("__dt__val__{}", lit);
                                new_val_names.insert(vn.clone());
                                cx(&vn)
                            })
                            .collect();
                        out.push(clause([cx(an)], head));
                    }
                }
            }
        }
    }
    for (union, members) in unions {
        out.push(clause([cx(union)], members.iter().map(|member| cx(member)).collect::<Vec<_>>()));
    }
    // Excluded middle of every complement range (see above).
    for (complement, operand) in complements {
        out.push(clause([], [cx(complement), cx(operand)]));
    }
    // Integral cell covers and IEEE gap covers.
    for (range, heads) in cell_covers {
        out.push(clause([cx(range)], heads.iter().map(|head| cx(head)).collect::<Vec<_>>()));
    }
    // relations for value concepts introduced by the covers (against the
    // pre-existing entries) — one more pass, no further covers
    if !new_val_names.is_empty() {
        let fresh: Vec<DtEntry> = new_val_names
            .iter()
            .filter(|n| !names.contains(*n))
            .filter_map(|n| classify_name(n))
            .collect();
        for f in &fresh {
            if let DtEntry::Value(fname, fval) = f {
                push_singleton(&mut out, fname, decided(fval), local(fval), mode, &mut budget);
                for chain in &ieee_chains {
                    emit_value_vs_ieee_chain(&mut out, fname, fval, chain);
                }
            }
        }
        for f in &fresh {
            let (fname, fval) = match f {
                DtEntry::Value(n, v) => (n, v),
                _ => continue,
            };
            for e in &entries {
                match e {
                    DtEntry::Value(en, ev) => match val_eq(fval, ev) {
                        Some(true) => {
                            out.push(clause([cx(fname)], [cx(en)]));
                            out.push(clause([cx(en)], [cx(fname)]));
                        }
                        Some(false) => out.push(clause([cx(fname), cx(en)], [])),
                        None => {}
                    },
                    DtEntry::Range(en, er) => {
                        if in_chain(en) {
                            continue;
                        }
                        match val_in_range(fval, er) {
                            Some(true) => out.push(clause([cx(fname)], [cx(en)])),
                            Some(false) => out.push(clause([cx(fname), cx(en)], [])),
                            None => {}
                        }
                    }
                }
            }
            // and among the fresh values themselves
            for g in &fresh {
                let (gname, gval) = match g {
                    DtEntry::Value(n, v) => (n, v),
                    _ => continue,
                };
                if gname <= fname {
                    continue;
                }
                match val_eq(fval, gval) {
                    Some(true) => {
                        out.push(clause([cx(fname)], [cx(gname)]));
                        out.push(clause([cx(gname)], [cx(fname)]));
                    }
                    Some(false) => out.push(clause([cx(fname), cx(gname)], [])),
                    None => {}
                }
            }
        }
    }
    out.extend(vocabulary.extra.iter().cloned());
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn complement_ranges_get_their_excluded_middle() {
        let _test_env = crate::test_env::read();
        use super::*;
        let names = |list: &[&str]| list.iter().map(|n| n.to_string()).collect::<BTreeSet<String>>();
        let not_int = "__dt__c__DataComplementOf(xsd:integer)";
        let int = "__dt__integer";
        assert_eq!(complement_operand_name(not_int).as_deref(), Some(int));
        assert_eq!(complement_operand_name(int), None);
        assert_eq!(complement_operand_name("__dt__c__DataUnionOf(xsd:integer xsd:string)"), None);
        assert!(is_complement_range(not_int) && !is_complement_range(int));
        // The operand joins the vocabulary; excluded middle and disjointness.
        let clauses = datatype_relation_clauses(&names(&[not_int]), 8);
        assert!(clauses.contains(&clause([], [cx(not_int), cx(int)])));
        assert!(clauses.contains(&clause([cx(not_int), cx(int)], [])));
        // Nested complements close transitively: ¬¬int ≡ int.
        let nn = "__dt__c__DataComplementOf(DataComplementOf(xsd:integer))";
        let clauses = datatype_relation_clauses(&names(&[nn]), 8);
        assert!(clauses.contains(&clause([], [cx(nn), cx(not_int)])));
        assert!(clauses.contains(&clause([], [cx(not_int), cx(int)])));
        assert!(clauses.contains(&clause([cx(nn)], [cx(int)])));
        assert!(clauses.contains(&clause([cx(int)], [cx(nn)])));
        assert!(clauses.contains(&clause([cx(nn), cx(not_int)], [])));
        // A complex operand keeps its canonical text, and its own cover.
        let not_one = "__dt__c__DataComplementOf(DataOneOf(\"1\"^^xsd:integer))";
        let one = "__dt__c__DataOneOf(\"1\"^^xsd:integer)";
        let value = "__dt__val__\"1\"^^xsd:integer";
        assert_eq!(complement_operand_name(not_one).as_deref(), Some(one));
        let clauses = datatype_relation_clauses(&names(&[not_one, value]), 8);
        assert!(clauses.contains(&clause([], [cx(not_one), cx(one)])));
        assert!(clauses.contains(&clause([cx(one)], [cx(value)])));
        assert!(clauses.contains(&clause([cx(not_one), cx(value)], [])));
        // Role groups: the operand follows the complement into its group, so
        // the group-local relations (here the value membership) are emitted.
        let groups = vec![names(&[not_one]), names(&[value])];
        let grouped = datatype_relation_clauses_grouped(&names(&[not_one, value]), 8, Some(&groups));
        assert!(grouped.contains(&clause([], [cx(not_one), cx(one)])));
        assert!(grouped.contains(&clause([cx(not_one), cx(value)], [])));
        // Vocabularies without a complement are unchanged in shape.
        let plain = datatype_relation_clauses(&names(&[int, "__dt__string"]), 8);
        assert!(plain.iter().all(|c| !c.body.is_empty() || c.head.len() != 2));
    }

    #[test]
    fn ieee_facet_ranges_preserve_discrete_bounds_and_partitions() {
        let _test_env = crate::test_env::read();
        for kind in ["float", "double"] {
            let range = |facet: &str, value: &str| parse_complex(&format!(
                "DatatypeRestriction(xsd:{kind} xsd:{facet} \"{value}\"^^xsd:{kind})"));
            let fast = range("maxExclusive", "0.01");
            let very_fast = range("maxExclusive", "0.002");
            assert_eq!(range_subsumed(&very_fast, &fast), Some(true));
            assert_eq!(range_subsumed(&fast, &very_fast), Some(false));
            assert_eq!(range_subsumed(&fast, &range_of_named(&format!("xsd:{kind}"))), Some(true));
            assert_eq!(range_subsumed(&range_of_named(&format!("xsd:{kind}")), &fast), Some(false));
            assert_eq!(range_disjoint(&fast, &range_of_named("xsd:decimal")), Some(true));
            let zero = parse_complex(&format!("DatatypeRestriction(xsd:{kind} xsd:minInclusive \"-0\"^^xsd:{kind} xsd:maxInclusive \"0\"^^xsd:{kind})"));
            for lexical in ["0", "-0"] {
                let value = parse_literal(&format!("\"{lexical}\"^^xsd:{kind}")).unwrap().0;
                assert_eq!(val_in_range(&value, &zero), Some(true));
                assert_eq!(val_in_range(&value, &range("minExclusive", "0")), Some(false));
                assert_eq!(val_in_range(&value, &range("maxExclusive", "-0")), Some(false));
            }
            let nan = parse_literal(&format!("\"NaN\"^^xsd:{kind}")).unwrap().0;
            assert_eq!(val_in_range(&nan, &fast), Some(false));
            for facet in ["minInclusive", "minExclusive", "maxInclusive", "maxExclusive"] {
                assert_eq!(enumerate_range(&range(facet, "NaN"), 8), Some(vec![]));
            }
            assert_eq!(enumerate_range(&range("minExclusive", "INF"), 8), Some(vec![]));
            assert_eq!(enumerate_range(&range("maxExclusive", "-INF"), 8), Some(vec![]));
            let inf = parse_literal(&format!("\"INF\"^^xsd:{kind}")).unwrap().0;
            assert_eq!(val_in_range(&inf, &range("minInclusive", "INF")), Some(true));
            let tiny = if kind == "float" { "1.40129846e-45" } else { "4.9406564584124654e-324" };
            let gap = parse_complex(&format!("DatatypeRestriction(xsd:{kind} xsd:minExclusive \"0\"^^xsd:{kind} xsd:maxExclusive \"{tiny}\"^^xsd:{kind})"));
            assert_eq!(enumerate_range(&gap, 8), Some(vec![]));
            let repeated = parse_complex(&format!("DatatypeRestriction(xsd:{kind} xsd:maxInclusive \"0\"^^xsd:{kind} xsd:maxExclusive \"-0\"^^xsd:{kind})"));
            assert_eq!(range_subsumed(&repeated, &range("maxExclusive", "0")), Some(true));
            assert_eq!(range_disjoint(&repeated, &zero), Some(true));
        }
        let a = parse_complex("DatatypeRestriction(xsd:float xsd:minInclusive \"1\"^^xsd:float)");
        let b = parse_complex("DatatypeRestriction(xsd:double xsd:minInclusive \"1\"^^xsd:double)");
        assert_eq!(range_disjoint(&a, &b), Some(true));
        assert_eq!(range_subsumed(&a, &b), Some(false));
        assert!(matches!(parse_complex("DatatypeRestriction(xsd:float xsd:minInclusive \"1\"^^xsd:double)"), DRange::Unknown));
    }


    #[test]
    fn relation_decidability_rejects_unknowns_and_accepts_concrete_values() {
        let _test_env = crate::test_env::read();
        let names = ["__dt__string", "__dt__float",
            "__dt__val__\"label\"^^xsd:string", "__dt__val__\"1.0\"^^xsd:float",
            "__dt__val__\"2.0\"^^xsd:float"].into_iter().map(str::to_owned).collect();
        assert!(super::datatype_relations_decidable(&names).is_ok());
        let unknown = ["__dt__opaque".to_owned()].into_iter().collect();
        assert!(super::datatype_relations_decidable(&unknown).is_err());
        let unknown_range = ["__dt__unrecognized".to_owned()].into_iter().collect();
        assert!(super::datatype_relations_decidable(&unknown_range).is_err());
    }
    use super::*;

    #[test]
    fn complement_membership_negates_only_decided_value_relations() {
        let _test_env = crate::test_env::read();
        let value = parse_literal("\"list error\"").unwrap().0;
        let excluded = parse_complex("DataComplementOf(DataOneOf(\"list error\"))");
        assert_eq!(val_in_range(&value, &excluded), Some(false));
        let other = parse_literal("\"other error\"^^xsd:string").unwrap().0;
        assert_eq!(val_in_range(&other, &excluded), Some(true));
        let unknown = parse_complex("DataComplementOf(ex:unknown)");
        assert_eq!(val_in_range(&value, &unknown), None);
        let double = parse_complex("DataComplementOf(DataComplementOf(DataOneOf(\"list error\")))");
        assert_eq!(val_in_range(&value, &double), Some(true));
        assert_eq!(exact_literal_value_equal("\"list error\"", "\"list error\"^^xsd:string"), Some(true));
    }


    #[test]
    fn ieee_literal_identity_preserves_width_rounding_and_signed_zero() {
        let _test_env = crate::test_env::read();
        let value = |token: &str| parse_literal(token).unwrap().0;
        assert_eq!(val_eq(&value("\"16777216\"^^xsd:float"),
            &value("\"16777217\"^^xsd:float")), Some(true));
        assert_eq!(val_eq(&value("\"16777216\"^^xsd:double"),
            &value("\"16777217\"^^xsd:double")), Some(false));
        assert_eq!(val_eq(&value("\"0\"^^xsd:float"),
            &value("\"-0\"^^xsd:float")), Some(false));
        assert_eq!(val_eq(&value("\"1\"^^xsd:float"),
            &value("\"1\"^^xsd:double")), Some(false));
        assert_eq!(val_eq(&value("\"1\"^^xsd:float"),
            &value("\"1\"^^xsd:integer")), Some(false));
        let names = names(&["__dt__float", "__dt__integer", "__dt__val__\"17\"^^xsd:float"]);
        let clauses = datatype_relation_clauses(&names, 8);
        assert!(clauses.iter().any(|clause| clause.head.is_empty()
            && format!("{:?}", clause.body).contains("val__")
            && format!("{:?}", clause.body).contains("integer")));
    }

    fn names(v: &[&str]) -> BTreeSet<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    /// Unary closure of `labels` on one node under the role-free Horn
    /// clauses of `clauses`; `None` when an empty-head clause fires.
    fn node_closure(clauses: &[DLClause], labels: &[&str]) -> Option<BTreeSet<String>> {
        let mut set: BTreeSet<String> = labels.iter().map(|s| s.to_string()).collect();
        loop {
            let before = set.len();
            for clause in clauses {
                let body: Option<Vec<&str>> = clause.body.iter().map(|atom| match atom {
                    Atom::Concept(name, Term::Var(v)) if v == "x" => Some(name.as_str()),
                    _ => None,
                }).collect();
                let Some(body) = body else { continue };
                if !body.iter().all(|name| set.contains(*name)) {
                    continue;
                }
                match clause.head.as_slice() {
                    [] => return None,
                    [Atom::Concept(name, Term::Var(v))] if v == "x" => { set.insert(name.clone()); }
                    _ => {}
                }
            }
            if set.len() == before {
                return Some(set);
            }
        }
    }

    fn linear_vocabulary(n: usize) -> (Vec<String>, Vec<String>, BTreeSet<String>) {
        // `n` integer values (some spelled twice), strings, and ranges.
        let mut values: Vec<String> = (0..n).map(|i| format!("__dt__val__\"{i}\"^^xsd:integer")).collect();
        values.push("__dt__val__\"007\"^^xsd:integer".to_string());
        values.push("__dt__val__\"7.0\"^^xsd:decimal".to_string());
        values.extend((0..50).map(|i| format!("__dt__val__\"s{i}\"^^xsd:string")));
        let ranges: Vec<String> = vec![
            "__dt__xsd:integer".to_string(),
            "__dt__xsd:string".to_string(),
            "__dt__xsd:nonNegativeInteger".to_string(),
            "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"500\"^^xsd:integer)".to_string(),
        ];
        let all: BTreeSet<String> = values.iter().chain(ranges.iter()).cloned().collect();
        (values, ranges, all)
    }

    #[test]
    fn linear_form_decides_every_pair_like_the_pairwise_form() {
        let _test_env = crate::test_env::read();
        let (values, ranges, all) = linear_vocabulary(1200);
        let linear = datatype_relation_clauses(&all, 8);
        assert!(linear.iter().any(|c| format!("{c:?}").contains("__dt__aux__digit__")), "linear form expected");
        // Clause count is near-linear, far below the 1,252²/2 pairs.
        assert!(linear.len() < 40_000, "{}", linear.len());
        let small: Vec<&String> = values.iter().step_by(97).chain(values.iter().rev().take(3)).collect();
        for (i, a) in small.iter().enumerate() {
            for b in small.iter().skip(i + 1) {
                let (av, bv) = (classify_name(a), classify_name(b));
                let (Some(DtEntry::Value(_, av)), Some(DtEntry::Value(_, bv))) = (av, bv) else { panic!() };
                let clash = node_closure(&linear, &[a, b]).is_none();
                assert_eq!(clash, val_eq(&av, &bv) == Some(false), "{a} {b}");
            }
            for r in &ranges {
                let Some(DtEntry::Value(_, av)) = classify_name(a) else { panic!() };
                let Some(DtEntry::Range(_, rr)) = classify_name(r) else { panic!() };
                let closure = node_closure(&linear, &[a]);
                let with_range = node_closure(&linear, &[a, r]);
                match val_in_range(&av, &rr) {
                    Some(true) => assert!(closure.unwrap().contains(r.as_str()), "{a} in {r}"),
                    Some(false) => assert!(with_range.is_none(), "{a} not in {r}"),
                    None => {}
                }
            }
        }
        // `"007"` and `"7.0"^^decimal` are the value 7.
        let seven = "__dt__val__\"7\"^^xsd:integer";
        for other in ["__dt__val__\"007\"^^xsd:integer", "__dt__val__\"7.0\"^^xsd:decimal"] {
            assert!(node_closure(&linear, &[seven]).unwrap().contains(other));
            assert!(node_closure(&linear, &[seven, other]).is_some());
        }
    }

    #[test]
    fn small_vocabularies_keep_the_pairwise_form() {
        let _test_env = crate::test_env::read();
        let (_, _, all) = linear_vocabulary(20);
        let clauses = datatype_relation_clauses(&all, 8);
        assert!(!clauses.iter().any(|c| format!("{c:?}").contains("__dt__aux__")));
    }

    #[test]
    fn singleton_elision_keeps_undecided_values() {
        let _test_env = crate::test_env::read();
        let ns = names(&["__dt__val__\"1\"^^xsd:integer", "__dt__val__\"x\"^^ex:opaque", "__dt__xsd:integer"]);
        let kept = datatype_relation_clauses_with(&ns, 8, None, false);
        let elided = datatype_relation_clauses_with(&ns, 8, None, true);
        let singleton = |clauses: &[DLClause], name: &str| clauses.contains(&singleton_clause(name));
        assert!(singleton(&kept, "__dt__val__\"1\"^^xsd:integer"));
        // `val_eq(1, x^^ex:opaque)` is undecided, so `1` is not fully
        // decided (`fullyDecided` of DataValueSingletonElision.lean) and
        // keeps its singleton clause next to the opaque value.
        assert!(singleton(&elided, "__dt__val__\"1\"^^xsd:integer"));
        assert!(singleton(&elided, "__dt__val__\"x\"^^ex:opaque"));
        // Without an undecided value it is elided.
        let decided = names(&["__dt__val__\"1\"^^xsd:integer", "__dt__val__\"2\"^^xsd:integer", "__dt__xsd:integer"]);
        let elided = datatype_relation_clauses_with(&decided, 8, None, true);
        assert!(!singleton(&elided, "__dt__val__\"1\"^^xsd:integer"));
    }

    #[test]
    fn local_singletons_for_decided_values() {
        let _test_env = crate::test_env::read();
        let roles = vec!["p".to_string(), "q".to_string()];
        let one = "__dt__val__\"1\"^^xsd:integer";
        let opaque = "__dt__val__\"x\"^^ex:opaque";
        let decided = names(&[one, "__dt__val__\"2\"^^xsd:integer", "__dt__xsd:integer"]);
        let local = datatype_relation_clauses_mode(&decided, 8, None, SingletonMode::Local(&roles));
        // A fully decided value keeps its singleton clause and gets the local
        // singletons over both orders of every pair.
        assert!(local.contains(&singleton_clause(one)));
        for (p, q) in [("p", "p"), ("p", "q"), ("q", "p"), ("q", "q")] {
            assert!(local.contains(&local_singleton_clause(one, p, q)));
        }
        // Next to an opaque value neither is fully decided: singleton clauses only.
        let mixed = names(&[one, opaque, "__dt__xsd:integer"]);
        let local = datatype_relation_clauses_mode(&mixed, 8, None, SingletonMode::Local(&roles));
        assert!(local.contains(&singleton_clause(one)) && local.contains(&singleton_clause(opaque)));
        assert!(!local.contains(&local_singleton_clause(one, "p", "q")));
        assert!(!local.contains(&local_singleton_clause(opaque, "p", "q")));
        // `Keep` writes what it wrote before.
        assert_eq!(datatype_relation_clauses_mode(&mixed, 8, None, SingletonMode::Keep),
            datatype_relation_clauses_with(&mixed, 8, None, false));
    }

    #[test]
    fn derived_string_literals_are_string_values() {
        let _test_env = crate::test_env::read();
        let value = |text: &str| match classify_name(text) { Some(DtEntry::Value(_, v)) => v, _ => panic!("{text}") };
        let plain = value("__dt__val__\"abc\"");
        assert_eq!(val_eq(&plain, &value("__dt__val__\"abc\"^^xsd:token")), Some(true));
        // Under OWL 2 section 5.7, out-of-lexical-space derived strings stay opaque.
        assert!(matches!(value("__dt__val__\" abc \"^^xsd:token"), Val::Opaque(_)));
        assert_eq!(val_eq(&plain, &value("__dt__val__\"abc\"^^xsd:NCName")), Some(true));
        assert_eq!(val_eq(&plain, &value("__dt__val__\"abd\"^^xsd:token")), Some(false));
        assert!(matches!(value("__dt__val__\"a\tb\"^^xsd:normalizedString"), Val::Opaque(_)));
        assert_eq!(val_eq(&value("__dt__val__\"a  b\""), &value("__dt__val__\"a  b\"^^xsd:normalizedString")), Some(true));
        // An ill-typed name and a non-ASCII name stay opaque.
        assert!(matches!(value("__dt__val__\"1abc\"^^xsd:NCName"), Val::Opaque(_)));
        assert!(matches!(value("__dt__val__\"\u{e9}t\u{e9}\"^^xsd:Name"), Val::Opaque(_)));
        // Membership of a string in the derived types.
        let token = match classify_name("__dt__xsd:token") { Some(DtEntry::Range(_, r)) => r, _ => panic!() };
        assert_eq!(val_in_range(&plain, &token), Some(true));
        assert_eq!(val_in_range(&value("__dt__val__\" abc\""), &token), Some(false));
    }

    #[test]
    fn exhaustible_ranges_need_covers() {
        let _test_env = crate::test_env::read();
        let range = "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"9\"^^xsd:integer)";
        let mut ns: Vec<String> = (1..=9).map(|i| format!("__dt__val__\"{i}\"^^xsd:integer")).collect();
        ns.push(range.to_string());
        let all: BTreeSet<String> = ns.iter().cloned().collect();
        assert_eq!(exhaustible_ranges(&all, 0), vec![(range.to_string(), 9)]);
        // Seven named values leave two unnamed ones for one successor.
        let seven: BTreeSet<String> = ns.iter().skip(2).cloned().collect();
        assert!(exhaustible_ranges(&seven, 0).is_empty());
        // Two forced-distinct successors exhaust it again.
        assert_eq!(exhaustible_ranges(&seven, 2).len(), 1);
        assert!(range_has_cover(range, 9) && !range_has_cover(range, 8));
    }

    #[test]
    fn exhaustible_ranges_count_data_one_of_values_deduplicated_and_skip_one_of_targets() {
        let _test_env = crate::test_env::read();
        let range = "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"9\"^^xsd:integer)";
        let oneof9 = "__dt__c__DataOneOf(\"1\"^^xsd:integer \"2\"^^xsd:integer \"3\"^^xsd:integer \"4\"^^xsd:integer \"5\"^^xsd:integer \"6\"^^xsd:integer \"7\"^^xsd:integer \"8\"^^xsd:integer \"9\"^^xsd:integer)";
        let oneof8 = "__dt__c__DataOneOf(\"1\"^^xsd:integer \"2\"^^xsd:integer \"3\"^^xsd:integer \"4\"^^xsd:integer \"5\"^^xsd:integer \"6\"^^xsd:integer \"7\"^^xsd:integer \"8\"^^xsd:integer)";
        // DataOneOf(1..9) exhausts integer[1, 9] with bound=0; DataOneOf itself is not returned.
        assert_eq!(exhaustible_ranges(&names(&[range, oneof9]), 0), vec![(range.to_string(), 9)]);
        // DataOneOf(1..8) exhausts integer[1, 9] with bound=2 (and bound=0 leaves 1, 9 <= 8+1).
        assert_eq!(exhaustible_ranges(&names(&[range, oneof8]), 2), vec![(range.to_string(), 9)]);
        // Duplicate lexical spellings of one value count once, not ten times.
        let dups = "__dt__c__DataOneOf(\"1\"^^xsd:integer \"01\"^^xsd:short \"1.0\"^^xsd:decimal \"+1\"^^xsd:int \"1\"^^xsd:byte \"1\"^^xsd:long \"1\"^^xsd:unsignedByte \"1\"^^xsd:positiveInteger \"1\"^^xsd:nonNegativeInteger \"1\"^^xsd:unsignedInt)";
        assert!(exhaustible_ranges(&names(&[range, dups]), 0).is_empty());
        // DataOneOf nested inside complement/union/intersection still contributes its values.
        let comp_oneof = format!("__dt__c__DataComplementOf({})", oneof9.strip_prefix("__dt__c__").unwrap());
        assert_eq!(exhaustible_ranges(&names(&[range, &comp_oneof]), 0), vec![(range.to_string(), 9)]);
        // Large DataOneOf alone never returns itself as exhaustible (would inflate cover_cap).
        let big_oneof = format!(
            "__dt__c__DataOneOf({})",
            (1..=300).map(|i| format!("\"s{i}\"^^xsd:string")).collect::<Vec<_>>().join(" ")
        );
        assert!(exhaustible_ranges(&names(&[&big_oneof, "__dt__unsignedByte"]), 0).is_empty());
    }

    #[test]
    fn integral_exclusive_bounds_tighten_in_subsumed_and_disjoint() {
        let _test_env = crate::test_env::read();
        let p = |text: &str| parse_complex(text);
        let n = |name: &str| range_of_named(name);
        // Witness 1: short(5, 16] = {6..16} ⊆ {6..17} = short[6, 17].
        let s_excl = p("DatatypeRestriction(xsd:short xsd:minExclusive \"5\"^^xsd:short xsd:maxInclusive \"16\"^^xsd:short)");
        let s_incl = p("DatatypeRestriction(xsd:short xsd:minInclusive \"6\"^^xsd:short xsd:maxInclusive \"17\"^^xsd:short)");
        assert_eq!(range_subsumed(&s_excl, &s_incl), Some(true));
        assert_eq!(range_subsumed(&s_incl, &s_excl), Some(false));
        // Exclusive on both sides: integer(5, 17) ≡ integer[6, 16].
        let i_open = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"5\"^^xsd:integer xsd:maxExclusive \"17\"^^xsd:integer)");
        let i_closed = p("DatatypeRestriction(xsd:integer xsd:minInclusive \"6\"^^xsd:integer xsd:maxInclusive \"16\"^^xsd:integer)");
        assert_eq!(range_subsumed(&i_open, &i_closed), Some(true));
        assert_eq!(range_subsumed(&i_closed, &i_open), Some(true));
        // Exclusive bounds vs named integer subtypes.
        let gt_neg1 = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"-1\"^^xsd:integer)");
        assert_eq!(range_subsumed(&gt_neg1, &n("xsd:nonNegativeInteger")), Some(true));
        assert_eq!(range_subsumed(&n("xsd:nonNegativeInteger"), &gt_neg1), Some(true));
        let gt_0 = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"0\"^^xsd:integer)");
        assert_eq!(range_subsumed(&gt_0, &n("xsd:positiveInteger")), Some(true));
        let lt_1 = p("DatatypeRestriction(xsd:integer xsd:maxExclusive \"1\"^^xsd:integer)");
        assert_eq!(range_subsumed(&lt_1, &n("xsd:nonPositiveInteger")), Some(true));
        let lt_0 = p("DatatypeRestriction(xsd:integer xsd:maxExclusive \"0\"^^xsd:integer)");
        assert_eq!(range_subsumed(&lt_0, &n("xsd:negativeInteger")), Some(true));
        let byte_open = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"-129\"^^xsd:integer xsd:maxExclusive \"128\"^^xsd:integer)");
        assert_eq!(range_subsumed(&byte_open, &n("xsd:byte")), Some(true));
        assert_eq!(range_subsumed(&n("xsd:byte"), &byte_open), Some(true));
        let ubyte_open = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"-1\"^^xsd:integer xsd:maxExclusive \"256\"^^xsd:integer)");
        assert_eq!(range_subsumed(&ubyte_open, &n("xsd:unsignedByte")), Some(true));
        assert_eq!(range_subsumed(&n("xsd:unsignedByte"), &ubyte_open), Some(true));
        // Disjoint exclusive integer ranges: (5, 26) = [6, 25] vs (25, 46) = [26, 45].
        let left = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"5\"^^xsd:integer xsd:maxExclusive \"26\"^^xsd:integer)");
        let right = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"25\"^^xsd:integer xsd:maxExclusive \"46\"^^xsd:integer)");
        assert_eq!(range_disjoint(&left, &right), Some(true));
        // Dense open gap (5, 6) is disjoint from xsd:integer, and NOT tightened to [6, 17].
        let dec_gap = p("DatatypeRestriction(xsd:decimal xsd:minExclusive \"5\"^^xsd:decimal xsd:maxExclusive \"6\"^^xsd:decimal)");
        assert_eq!(range_disjoint(&dec_gap, &n("xsd:integer")), Some(true));
        let dec_excl = p("DatatypeRestriction(xsd:decimal xsd:minExclusive \"5\"^^xsd:decimal xsd:maxInclusive \"16\"^^xsd:decimal)");
        let dec_incl = p("DatatypeRestriction(xsd:decimal xsd:minInclusive \"6\"^^xsd:decimal xsd:maxInclusive \"17\"^^xsd:decimal)");
        assert_eq!(range_subsumed(&dec_excl, &dec_incl), Some(false));
        // Empty integral gap (5, 6) is subsumed by and disjoint from every range.
        let int_empty = p("DatatypeRestriction(xsd:integer xsd:minExclusive \"5\"^^xsd:integer xsd:maxExclusive \"6\"^^xsd:integer)");
        assert_eq!(range_subsumed(&int_empty, &n("xsd:string")), Some(true));
        assert_eq!(range_disjoint(&int_empty, &DRange::Top), Some(true));
        // Extreme i128::MAX exclusive bound never overflows or panics.
        let gt_max = p(&format!("DatatypeRestriction(xsd:integer xsd:minExclusive \"{}\"^^xsd:integer)", i128::MAX));
        assert_eq!(range_subsumed(&gt_max, &n("xsd:integer")), Some(true));
        let empty_max = p(&format!("DatatypeRestriction(xsd:integer xsd:minExclusive \"{}\"^^xsd:integer xsd:maxInclusive \"{}\"^^xsd:integer)", i128::MAX, i128::MAX));
        assert_eq!(enumerate_range(&empty_max, 8), Some(vec![]));
        assert_eq!(range_size(&empty_max), Some(0));
    }

    #[test]
    fn finite_range_sizes_and_covers() {
        let _test_env = crate::test_env::read();
        let range = |text: &str| match classify_name(text) { Some(DtEntry::Range(_, r)) => r, _ => panic!("{text}") };
        assert_eq!(range_size(&range("__dt__xsd:unsignedByte")), Some(256));
        assert_eq!(range_size(&range("__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"9\"^^xsd:integer)")), Some(9));
        assert_eq!(range_size(&range("__dt__c__DataOneOf(\"1\"^^xsd:integer \"1.0\"^^xsd:decimal \"2\"^^xsd:integer)")), Some(2));
        assert_eq!(range_size(&range("__dt__xsd:string")), Some(u128::MAX));
        let point = range("__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float xsd:maxInclusive \"1.0\"^^xsd:float)");
        assert_eq!(range_size(&point), Some(1));
        let cover = enumerate_range(&point, 8).unwrap();
        assert_eq!(cover.len(), 1);
        let Some(DtEntry::Value(_, value)) = classify_name(&format!("__dt__val__{}", cover[0])) else { panic!() };
        assert_eq!(val_in_range(&value, &point), Some(true));
        // Signed zeros are two values.
        let zero = range("__dt__c__DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double xsd:maxInclusive \"0.0\"^^xsd:double)");
        assert_eq!(enumerate_range(&zero, 8).unwrap().len(), 2);
        assert_eq!(enumerate_range(&range("__dt__xsd:unsignedByte"), 300).unwrap().len(), 256);
        let ns = names(&["__dt__xsd:unsignedByte", "__dt__c__DatatypeRestriction(xsd:token xsd:pattern \"a\")"]);
        assert_eq!(ranges_beyond_cover(&ns, 8, 1), Vec::<String>::new());
        assert_eq!(ranges_beyond_cover(&ns, 8, 300).len(), 2);
        assert_eq!(ranges_beyond_cover(&ns, 300, 300).len(), 1, "the pattern range has no size");
    }

    fn has_pair_clash(clauses: &[DLClause], left: &str, right: &str) -> bool {
        clauses.iter().any(|clause| {
            if !clause.head.is_empty() || clause.body.len() != 2 {
                return false;
            }
            let names: BTreeSet<&str> = clause
                .body
                .iter()
                .filter_map(|atom| match atom {
                    Atom::Concept(name, _) => Some(name.as_str()),
                    _ => None,
                })
                .collect();
            names.contains(left) && names.contains(right)
        })
    }

    #[test]
    fn value_membership_and_tower() {
        let _test_env = crate::test_env::read();
        let ns = names(&[
            "__dt__val__\"5\"^^xsd:int",
            "__dt__xsd:integer",
            "__dt__xsd:decimal",
            "__dt__xsd:string",
        ]);
        let cls = datatype_relation_clauses(&ns, 8);
        let texts: Vec<String> = cls.iter().map(|c| format!("{:?}", c)).collect();
        // 5 ∈ integer, integer ⊑ decimal, 5 ∉ string (disjoint partition)
        assert!(
            texts
                .iter()
                .any(|t| t.contains("val__\\\"5\\\"") && t.contains("xsd:integer")),
            "missing membership: {:#?}",
            texts
        );
        assert!(
            cls.iter().any(|c| c.body.len() == 1
                && c.head.len() == 1
                && format!("{:?}", c.body[0]).contains("xsd:integer")
                && format!("{:?}", c.head[0]).contains("xsd:decimal")),
            "missing integer ⊑ decimal"
        );
        assert!(
            cls.iter().any(|c| c.head.is_empty()
                && c.body.len() == 2
                && format!("{:?}", c).contains("xsd:string")),
            "missing numeric/string disjointness"
        );
    }

    #[test]
    fn distinct_values_clash_equal_values_merge() {
        let _test_env = crate::test_env::read();
        let ns = names(&[
            "__dt__val__\"1\"^^xsd:int",
            "__dt__val__\"1.0\"^^xsd:decimal",
            "__dt__val__\"2\"^^xsd:int",
        ]);
        let cls = datatype_relation_clauses(&ns, 8);
        // "1"^^int = "1.0"^^decimal: bidirectional inclusion
        assert!(
            cls.iter()
                .filter(|c| c.body.len() == 1 && c.head.len() == 1)
                .count()
                >= 2,
            "missing value equality inclusions"
        );
        // "1" vs "2": disjoint
        assert!(
            cls.iter().any(|c| c.head.is_empty() && c.body.len() == 2),
            "missing distinct-value clash"
        );
    }

    #[test]
    fn lossy_lexical_families_do_not_emit_false_value_disjointness() {
        let _test_env = crate::test_env::read();
        // xsd:token collapses runs of whitespace, so these denote the same
        // string value despite different lexical forms.
        let token = "__dt__val__\"a  b\"^^xsd:token";
        let string = "__dt__val__\"a b\"^^xsd:string";
        let clauses = datatype_relation_clauses(&names(&[token, string]), 8);
        assert!(
            !has_pair_clash(&clauses, token, string),
            "whitespace collapse must not become value disjointness: {clauses:#?}"
        );

        // Both lexical forms round to 2^24 in the IEEE binary32 value space.
        let float_left = "__dt__val__\"16777216\"^^xsd:float";
        let float_right = "__dt__val__\"16777217\"^^xsd:float";
        let clauses = datatype_relation_clauses(&names(&[float_left, float_right]), 8);
        assert!(
            !has_pair_clash(&clauses, float_left, float_right),
            "binary32 rounding must not become value disjointness: {clauses:#?}"
        );
    }

    #[test]
    fn exact_bridge_value_oracle_keeps_only_proven_equalities() {
        let _test_env = crate::test_env::read();
        let value = |literal: &str| format!("__dt__val__{literal}");
        assert_eq!(
            bridge_exact_value_equal(
                &value("\"true\"^^xsd:boolean"),
                &value("\"1\"^^xsd:boolean")
            ),
            Some(true)
        );
        assert_eq!(
            bridge_exact_value_equal(
                &value("\"true\"^^xsd:boolean"),
                &value("\"false\"^^xsd:boolean")
            ),
            Some(false)
        );
        assert_eq!(
            bridge_exact_value_equal(&value("\"01\"^^xsd:integer"), &value("\"1\"^^xsd:integer")),
            Some(true)
        );
        assert_eq!(
            bridge_exact_value_equal(&value("\"1\"^^xsd:integer"), &value("\"2\"^^xsd:integer")),
            Some(false)
        );
        assert_eq!(
            bridge_exact_value_equal(
                &value("\"alpha\"^^xsd:string"),
                &value("\"beta\"^^xsd:string")
            ),
            Some(false)
        );
        assert_eq!(
            bridge_exact_value_equal(&value("\"a  b\"^^xsd:token"), &value("\"a b\"^^xsd:string")),
            None
        );
        assert_eq!(
            bridge_exact_value_equal(
                &value("\"16777216\"^^xsd:float"),
                &value("\"16777217\"^^xsd:float")
            ),
            Some(true)
        );
        assert_eq!(bridge_exact_value_equal(&value("\"0\"^^xsd:float"),
            &value("\"-0\"^^xsd:float")), Some(false));
        assert_eq!(bridge_exact_value_equal(&value("\"1\"^^xsd:float"),
            &value("\"2\"^^xsd:float")), Some(false));
    }

    #[test]
    fn builtin_datatypes_require_the_exact_standard_namespace() {
        let _test_env = crate::test_env::read();
        const XSD_BOOLEAN: &str = "<http://www.w3.org/2001/XMLSchema#boolean>";
        const CUSTOM_BOOLEAN: &str = "<http://example.org/types#boolean>";
        const RDFS_LITERAL: &str = "<http://www.w3.org/2000/01/rdf-schema#Literal>";

        assert_eq!(datatype_concept_key("xsd:boolean"), "boolean");
        assert_eq!(datatype_concept_key(XSD_BOOLEAN), "boolean");
        assert_eq!(datatype_concept_key("rdfs:Literal"), "Literal");
        assert_eq!(datatype_concept_key(RDFS_LITERAL), "Literal");

        let prefixed_custom = datatype_concept_key("ex:boolean");
        let full_custom = datatype_concept_key(CUSTOM_BOOLEAN);
        assert!(prefixed_custom.starts_with("iri__"));
        assert!(full_custom.starts_with("iri__"));
        assert_ne!(prefixed_custom, "boolean");
        assert_ne!(full_custom, "boolean");
        assert_ne!(prefixed_custom, full_custom);

        // A custom datatype whose local name is Literal is not data top.
        let custom_top_collision = datatype_concept_key("ex:Literal");
        assert!(matches!(
            range_of_internal_name(&custom_top_collision),
            DRange::Unknown
        ));
        assert!(matches!(range_of_named("ex:Literal"), DRange::Unknown));
    }

    #[test]
    fn plain_literal_is_not_data_top() {
        let _test_env = crate::test_env::read();
        assert!(matches!(range_of_named("rdfs:Literal"), DRange::Top));
        assert!(matches!(
            range_of_named("rdf:PlainLiteral"),
            DRange::Named(NamedDt { kind: "PlainLiteral", .. })
        ));
        assert!(matches!(
            range_of_internal_name("PlainLiteral"),
            DRange::Named(NamedDt { kind: "PlainLiteral", .. })
        ));

        let integer = "__dt__integer";
        let plain = "__dt__PlainLiteral";
        let clauses = datatype_relation_clauses(&names(&[integer, plain]), 8);
        assert!(
            !clauses.iter().any(|clause| {
                clause.body.len() == 1
                    && clause.head.len() == 1
                    && format!("{:?}", clause.body[0]).contains(integer)
                    && format!("{:?}", clause.head[0]).contains(plain)
            }),
            "integer must not be subsumed by rdf:PlainLiteral: {clauses:#?}"
        );
    }

    #[test]
    fn custom_builtin_suffixes_never_enter_the_exact_value_or_bridge_oracle() {
        let _test_env = crate::test_env::read();
        assert_eq!(
            exact_literal_value_equal("\"1\"^^ex:boolean", "\"true\"^^ex:boolean"),
            None
        );
        assert_eq!(
            exact_literal_value_equal("\"5\"^^ex:integer", "\"05\"^^ex:integer"),
            None
        );
        assert_eq!(
            exact_literal_value_equal(
                "\"1\"^^xsd:boolean",
                "\"true\"^^<http://www.w3.org/2001/XMLSchema#boolean>"
            ),
            Some(true)
        );

        let left = "__dt__val__\"1\"^^ex:boolean";
        let right = "__dt__val__\"true\"^^ex:boolean";
        let clauses = datatype_relation_clauses(&names(&[left, right]), 8);
        assert!(
            !has_pair_clash(&clauses, left, right),
            "custom boolean lexical forms must not be declared distinct: {clauses:#?}"
        );

        let custom = format!("__dt__{}", datatype_concept_key("ex:boolean"));
        assert!(!bridge_exact_atomic_name(&custom));
        assert!(!bridge_exact_atomic_name("__dt__ex:boolean"));
    }

    #[test]
    fn opaque_values_are_not_declared_outside_numeric_restrictions() {
        let _test_env = crate::test_env::read();
        let numeric =
            "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer)";
        for value in [
            "__dt__val__\"5\"^^ex:integer",
            "__dt__val__\"not-a-number\"^^xsd:float",
        ] {
            let clauses = datatype_relation_clauses(&names(&[value, numeric]), 8);
            assert!(
                !has_pair_clash(&clauses, value, numeric),
                "opaque value was falsely excluded from a numeric range: {clauses:#?}"
            );
        }

        let custom_facet =
            "__dt__c__DatatypeRestriction(xsd:integer ex:minInclusive \"0\"^^xsd:integer)";
        let clauses = datatype_relation_clauses(&names(&[custom_facet, "__dt__integer"]), 8);
        assert!(
            !clauses
                .iter()
                .any(|clause| clause.body.len() == 1 && clause.head.len() == 1),
            "a custom facet IRI must keep the restriction opaque: {clauses:#?}"
        );
    }

    #[test]
    fn explicit_finite_cover_is_not_truncated_by_interval_enumeration_cap() {
        let _test_env = crate::test_env::read();
        let literals: Vec<_> = (0..17).map(|i| format!("\"v{i}\"^^xsd:string")).collect();
        let range = format!("__dt__c__DataOneOf({})", literals.join(" "));
        let clauses = datatype_relation_clauses(&[range.clone()].into_iter().collect(), 8);
        let expected: BTreeSet<_> = literals.iter().map(|v| format!("__dt__val__{v}")).collect();
        let cover = clauses.iter().find(|cl| cl.body == vec![cx(&range)]
            && cl.head.len() == expected.len()).expect("complete explicit cover");
        let actual: BTreeSet<_> = cover.head.iter().map(|atom| match atom {
            Atom::Concept(name, _) => name.clone(), _ => panic!("non-value cover atom"),
        }).collect();
        assert_eq!(actual, expected);
        for value in expected { assert!(clauses.contains(&singleton_clause(&value))); }
    }

    #[test]
    fn boolean_cover_enables_counting() {
        let _test_env = crate::test_env::read();
        let ns = names(&["__dt__xsd:boolean"]);
        let cls = datatype_relation_clauses(&ns, 8);
        // cover: boolean(x) -> val_true(x) | val_false(x), plus the clash
        // between the two fresh value concepts
        assert!(
            cls.iter().any(|c| c.body.len() == 1 && c.head.len() == 2),
            "missing boolean cover: {:?}",
            cls.len()
        );
        assert!(
            cls.iter().any(|c| c.head.is_empty() && c.body.len() == 2),
            "missing true/false clash"
        );
    }

    #[test]
    fn interval_subsumption_and_disjointness() {
        let _test_env = crate::test_env::read();
        let ns = names(&[
            "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"3\"^^xsd:integer)",
            "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer xsd:maxInclusive \"9\"^^xsd:integer)",
            "__dt__xsd:integer",
        ]);
        let cls = datatype_relation_clauses(&ns, 8);
        // both intervals ⊑ integer; intervals disjoint; [1,3] gets a cover
        assert!(
            cls.iter()
                .filter(|c| c.body.len() == 1 && c.head.len() == 1)
                .count()
                >= 2,
            "missing interval ⊑ integer"
        );
        assert!(
            cls.iter().any(|c| c.head.is_empty() && c.body.len() == 2),
            "missing interval disjointness"
        );
        assert!(
            cls.iter().any(|c| c.body.len() == 1 && c.head.len() == 3),
            "missing [1,3] cover"
        );
    }

    #[test]
    fn unknown_emits_nothing_wrong() {
        let _test_env = crate::test_env::read();
        // a pattern over a base other than xsd:string stays opaque: no
        // relations with string
        let ns = names(&[
            "__dt__c__DatatypeRestriction(xsd:token xsd:pattern \"[a-z]+\")",
            "__dt__xsd:string",
        ]);
        let cls = datatype_relation_clauses(&ns, 8);
        assert!(
            cls.is_empty(),
            "opaque range must emit nothing, got {}",
            cls.len()
        );
    }

    #[test]
    fn integer_and_ieee_float_do_not_get_false_inclusions() {
        let _test_env = crate::test_env::read();
        let ns = names(&[
            "__dt__integer",
            "__dt__float",
            "__dt__val__\"23\"^^xsd:integer",
        ]);
        let cls = datatype_relation_clauses(&ns, 8);
        assert!(
            !cls.iter().any(|clause| {
                clause.body.len() == 1
                    && clause.head.len() == 1
                    && format!("{:?}", clause.body[0]).contains("integer")
                    && format!("{:?}", clause.head[0]).contains("float")
            }),
            "integer must not be declared a subtype of IEEE float: {cls:#?}"
        );
        assert!(
            !cls.iter().any(|clause| {
                clause.body.len() == 1
                    && clause.head.len() == 1
                    && format!("{:?}", clause.body[0]).contains("val__\\\"23")
                    && format!("{:?}", clause.head[0]).contains("float")
            }),
            "integer literal membership in IEEE float needs a representability proof: {cls:#?}"
        );
    }

    #[test]
    fn lossy_named_datatype_shapes_do_not_imply_identity() {
        let _test_env = crate::test_env::read();
        for pair in [
            ["__dt__date", "__dt__time"],
            ["__dt__hexBinary", "__dt__base64Binary"],
        ] {
            let cls = datatype_relation_clauses(&names(&pair), 8);
            assert!(
                !cls.iter()
                    .any(|clause| clause.body.len() == 1 && clause.head.len() == 1),
                "distinct datatype identities were conflated for {pair:?}: {cls:#?}"
            );
        }
    }

    #[test]
    fn string_chain_inclusions_are_one_way() {
        let _test_env = crate::test_env::read();
        // XSD 1.1: every language tag is an NCName, hence a Name; the
        // converse fails (`a:b`).
        let cls = datatype_relation_clauses(&names(&["__dt__language", "__dt__Name"]), 8);
        let one_way = |from: &str, to: &str| cls.iter().any(|clause| clause.body.len() == 1 && clause.head.len() == 1
            && format!("{:?}", clause.body[0]).contains(from) && format!("{:?}", clause.head[0]).contains(to));
        assert!(one_way("__dt__language", "__dt__Name"));
        assert!(!one_way("__dt__Name", "__dt__language"));
    }

    #[test]
    fn rational_interval_is_not_mistaken_for_decimal_interval() {
        let _test_env = crate::test_env::read();
        let restricted = "__dt__c__DatatypeRestriction(owl:rational xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"1\"^^xsd:integer)";
        let cls = datatype_relation_clauses(&names(&[restricted, "__dt__decimal"]), 8);
        assert!(
            !cls.iter().any(|clause| {
                matches!(
                    (clause.body.as_slice(), clause.head.as_slice()),
                    ([Atom::Concept(body, _)], [Atom::Concept(head, _)])
                        if body == restricted && head == "__dt__decimal"
                )
            }),
            "a rational interval contains non-decimal rationals: {cls:#?}"
        );
    }

    #[test]
    fn bridge_finite_cover_checks_exact_values_and_aliases() {
        let _test_env = crate::test_env::read();
        let range = "__dt__c__DataOneOf(\"1\"^^xsd:int \"2\"^^xsd:int)";
        let one = "__dt__val__\"01\"^^xsd:positiveInteger";
        let two = "__dt__val__\"2\"^^xsd:integer";
        let three = "__dt__val__\"3\"^^xsd:integer";
        assert!(bridge_exact_atomic_name(range));
        assert!(bridge_exact_finite_cover(range, &[two, one, one]));
        assert!(!bridge_exact_finite_cover(range, &[one]));
        assert!(!bridge_exact_finite_cover(range, &[one, two, three]));
        assert!(!bridge_exact_atomic_name("__dt__c__DataOneOf(\"0\"^^xsd:positiveInteger)"));
        assert!(bridge_exact_atomic_name("__dt__c__DataOneOf(\"true\"^^xsd:boolean)"));
    }

    #[test]
    fn bridge_integer_literals_preserve_value_identity_and_declared_bounds() {
        let _test_env = crate::test_env::read();
        let integer = "__dt__val__\"1\"^^xsd:integer";
        for datatype in ["integer", "int", "nonNegativeInteger", "positiveInteger"] {
            let literal = format!("__dt__val__\"+01\"^^xsd:{datatype}");
            assert!(bridge_exact_atomic_name(&literal));
            assert_eq!(bridge_exact_value_equal(&literal, integer), Some(true));
            assert_eq!(bridge_exact_atomic_subsumed(&literal, "__dt__positiveInteger"), Some(true));
        }
        for literal in [
            "__dt__val__\"0\"^^xsd:positiveInteger",
            "__dt__val__\"-1\"^^xsd:nonNegativeInteger",
            "__dt__val__\"2147483648\"^^xsd:int",
            "__dt__val__\"-2147483649\"^^xsd:int",
            "__dt__val__\"1.0\"^^xsd:integer",
            "__dt__val__\"1e0\"^^xsd:positiveInteger",
        ] {
            assert!(!bridge_exact_atomic_name(literal), "invalid literal admitted: {literal}");
        }
    }

    #[test]
    fn bridge_integral_decimal_literals_preserve_integer_value_identity() {
        let _test_env = crate::test_env::read();
        for value in -16..=16 {
            let decimal = format!("__dt__val__\"{value}.000\"^^xsd:decimal");
            let integer = format!("__dt__val__\"{value}\"^^xsd:integer");
            assert!(bridge_exact_atomic_name(&decimal));
            assert_eq!(bridge_exact_value_equal(&decimal, &integer), Some(true));
            assert_eq!(bridge_exact_atomic_subsumed(&decimal, &integer), Some(true));
            assert_eq!(bridge_exact_atomic_subsumed(&integer, &decimal), Some(true));
            assert_eq!(bridge_exact_atomic_subsumed(&decimal, "__dt__integer"), Some(true));
            assert_eq!(bridge_exact_atomic_subsumed(&decimal, "__dt__decimal"), Some(true));
            assert_eq!(bridge_exact_atomic_subsumed(&decimal, "__dt__positiveInteger"), Some(value > 0));
            assert_eq!(bridge_exact_atomic_disjoint(&decimal, "__dt__string"), Some(true));
        }
        for spelling in ["+001.000", "1.", "01.0"] {
            let decimal = format!("__dt__val__\"{spelling}\"^^<http://www.w3.org/2001/XMLSchema#decimal>");
            assert_eq!(bridge_exact_value_equal(&decimal, "__dt__val__\"1\"^^xsd:integer"), Some(true));
        }
        assert_eq!(bridge_exact_value_equal("__dt__val__\"-.0\"^^xsd:decimal",
            "__dt__val__\"0\"^^xsd:integer"), Some(true));
        for spelling in ["1.5", "-0.25", "1E0", "NaN", "INF", ".", "--1", "1.0.0", " 1.0 ",
            "170141183460469231731687303715884105728"] {
            let decimal = format!("__dt__val__\"{spelling}\"^^xsd:decimal");
            assert!(!bridge_exact_atomic_name(&decimal), "unsupported or invalid decimal admitted: {spelling}");
        }
        assert!(!bridge_exact_atomic_name("__dt__val__\"1.0\"^^<http://example.org/decimal>"));
    }

    #[test]
    fn bridge_plain_string_literal_is_the_xsd_string_abbreviation() {
        let _test_env = crate::test_env::read();
        let plain = "__dt__val__\"makesStmtsAbout\"";
        let typed = "__dt__val__\"makesStmtsAbout\"^^xsd:string";
        assert!(bridge_exact_atomic_name(plain));
        assert_eq!(bridge_exact_value_equal(plain, typed), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(plain, "__dt__string"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(plain, "__dt__boolean"), Some(true));
        assert!(!bridge_exact_atomic_name("__dt__val__\"makesStmtsAbout\"@en"));
        assert!(!bridge_exact_atomic_name("__dt__val__\"makesStmtsAbout\"^^<http://km.test/string>"));
    }

    #[test]
    fn bridge_datetime_literals_preserve_owl_value_identity() {
        let _test_env = crate::test_env::read();
        let value = |text: &str| format!("__dt__val__\"{text}\"^^xsd:dateTime");
        let midnight = value("2000-03-01T00:00:00Z");
        let alias = value("2000-02-29T24:00:00.000+00:00");
        assert!(bridge_exact_atomic_name(&midnight));
        assert_eq!(bridge_exact_value_equal(&midnight, &alias), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(&midnight, "__dt__dateTime"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(&midnight, "__dt__string"), Some(true));
        // OWL uses XML Schema value identity, retaining the timezone offset.
        let est = value("1956-06-25T04:00:00-05:00");
        let cet = value("1956-06-25T10:00:00+01:00");
        assert_eq!(bridge_exact_value_equal(&est, &cet), Some(false));
        assert_eq!(bridge_exact_atomic_disjoint(&est, &cet), Some(true));
        assert_eq!(bridge_exact_value_equal(&midnight, &value("2000-03-01T00:00:00")), Some(false));
        for invalid in ["1900-02-29T00:00:00Z", "2000-01-01T00:00:00+14:01", "2000-01-01T24:00:01"] {
            assert!(!bridge_exact_atomic_name(&value(invalid)));
            assert_eq!(bridge_exact_value_equal(&midnight, &value(invalid)), None);
        }
    }

    #[test]
    fn bridge_tbox_datatype_extension_map_and_cells() {
        let _test_env = crate::test_env::read();
        let double = |text: &str| format!("__dt__val__\"{text}\"^^xsd:double");
        for name in ["__dt__anyURI", "__dt__double", "__dt__Literal", &double("1.0E-17"), &double("NaN"),
            &double("+INF"),
            "__dt__c__DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double xsd:maxInclusive \"1.0\"^^xsd:double)"] {
            assert!(bridge_tbox_atomic_name(name), "{name}");
            assert!(!bridge_exact_atomic_name(name), "narrow map unchanged for {name}");
        }
        for name in ["__dt__val__\"+Infinity\"^^xsd:double", "__dt__val__\" 1.0 \"^^xsd:double", "__dt__PlainLiteral",
            "__dt__c__DatatypeRestriction(xsd:double xsd:minInclusive \"0\"^^xsd:integer)",
            "__dt__c__DatatypeRestriction(xsd:double xsd:pattern \"1.*\")"] {
            assert!(!bridge_tbox_atomic_name(name), "{name}");
        }
        assert_eq!(bridge_exact_value_equal(&double("+INF"), &double("INF")), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint("__dt__anyURI", "__dt__string"), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed("__dt__anyURI", "__dt__Literal"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint("__dt__double", "__dt__float"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint("__dt__double", "__dt__decimal"), Some(true));
        assert_eq!(bridge_exact_value_equal(&double("1"), &double("1.0E0")), Some(true));
        assert_eq!(bridge_exact_value_equal(&double("0.0"), &double("-0.0")), Some(false));
        assert_eq!(bridge_exact_value_equal(&double("NaN"), &double("NaN")), Some(true));
        assert_eq!(bridge_exact_value_equal(&double("1.0"), "__dt__val__\"1.0\"^^xsd:float"), Some(false));
        let nonneg = "__dt__c__DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double)";
        let pos = "__dt__c__DatatypeRestriction(xsd:double xsd:minExclusive \"0.0\"^^xsd:double)";
        let neg = "__dt__c__DatatypeRestriction(xsd:double xsd:maxExclusive \"0.0\"^^xsd:double)";
        let unit = "__dt__c__DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double xsd:maxInclusive \"1.0\"^^xsd:double)";
        assert_eq!(bridge_exact_atomic_subsumed(&double("-0.0"), nonneg), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(&double("-0.0"), pos), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(&double("NaN"), nonneg), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(&double("NaN"), "__dt__double"), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(unit, nonneg), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(pos, neg), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(unit, pos), Some(false));
        assert_eq!(bridge_exact_atomic_disjoint(unit, pos), Some(false));
        // The SIO vocabulary: [0,1], (0,INF], [-INF,0) under xsd:double.
        let names = ["__dt__double", unit, pos, neg];
        let rel = |names: &[&str]| {
            let names: Vec<String> = names.iter().map(|n| n.to_string()).collect();
            let a = names.clone();
            let b = names;
            (move |i: usize, j: usize| i != j && bridge_exact_atomic_subsumed(&a[i], &a[j]) == Some(true),
             move |i: usize, j: usize| bridge_exact_atomic_disjoint(&b[i], &b[j]) == Some(true))
        };
        let (inclusion, disjoint) = rel(&names);
        assert_eq!(bridge_ieee_cells_realizable(&names, &[false; 4], &inclusion, &disjoint, &[], 2), Some(true));
        // With every interval body-sensitive the label {double} alone is
        // realized only by NaN: one value, so the certificate fails.
        assert_eq!(bridge_ieee_cells_realizable(&names, &[false, true, true, true], &inclusion, &disjoint, &[], 2), Some(false));
        // Missing inclusion evidence makes {[0,1]} without {double} admissible
        // in the graph; a sensitive double then has no realizing value.
        let no_inclusion = |_: usize, _: usize| false;
        assert_eq!(bridge_ieee_cells_realizable(&names, &[true, false, false, false], &no_inclusion, &disjoint, &[], 2), Some(false));
        // Signed zeros: [0,0] has two values unless both are present literals.
        let zero = "__dt__c__DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double xsd:maxInclusive \"0.0\"^^xsd:double)";
        let (inclusion, disjoint) = rel(&[zero]);
        assert_eq!(bridge_ieee_cells_realizable(&[zero], &[false], &inclusion, &disjoint, &[], 2), Some(true));
        assert_eq!(bridge_ieee_cells_realizable(&[zero], &[false], &inclusion, &disjoint, &[&double("-0.0")], 2), Some(false));
        assert_eq!(bridge_ieee_cells_realizable(&[zero, "__dt__float"], &[false, false], &inclusion, &disjoint, &[], 2), None);
    }

    #[test]
    fn bridge_tbox_datatype_extension_integral_difference_covers() {
        let _test_env = crate::test_env::read();
        let cover = |names: &[&str]| {
            let set: BTreeSet<String> = names.iter().map(|n| n.to_string()).collect();
            datatype_relation_clauses(&set, 8).into_iter()
                .filter(|clause| clause.body.len() == 1 && clause.head.len() >= 2)
                .map(|clause| format!("{:?} -> {:?}", clause.body, clause.head))
                .collect::<Vec<_>>()
        };
        let gap = cover(&["__dt__nonNegativeInteger", "__dt__positiveInteger"]);
        assert_eq!(gap.len(), 1, "{gap:?}");
        assert!(gap[0].contains("__dt__positiveInteger") && gap[0].contains("__dt__val__\\\"0\\\"^^xsd:integer"), "{gap:?}");
        // integer \ (positive ∪ negative) = {0}; integer \ positive alone is infinite.
        let both = cover(&["__dt__integer", "__dt__positiveInteger", "__dt__negativeInteger"]);
        assert!(both.iter().any(|c| c.starts_with("[Concept(\"__dt__integer\"") && c.contains("__dt__val__\\\"0\\\"^^xsd:integer")), "{both:?}");
        // integer is split by positiveInteger into the cells (<= 0) and positiveInteger.
        let split = cover(&["__dt__integer", "__dt__positiveInteger"]);
        assert!(split.len() == 1 && split[0].contains("maxInclusive \\\"0\\\"") && split[0].contains("__dt__positiveInteger"), "{split:?}");
        // Exclusive facets at an equal endpoint: nonNegativeInteger > 0 = positiveInteger.
        let positive = "__dt__c__DatatypeRestriction(xsd:nonNegativeInteger xsd:minExclusive \"0\"^^xsd:integer)";
        assert!(!bridge_exact_integral_cover("__dt__nonNegativeInteger", &[positive]));
        assert!(bridge_exact_integral_cover("__dt__nonNegativeInteger", &[positive, "__dt__val__\"0\"^^xsd:integer"]));
        // A wide difference becomes one interval cell.
        let wide = cover(&["__dt__unsignedByte", "__dt__c__DatatypeRestriction(xsd:unsignedByte xsd:minInclusive \"10\"^^xsd:integer)"]);
        assert!(wide.len() == 1 && wide[0].contains("maxInclusive \\\"9\\\""), "{wide:?}");
        assert_eq!(integral_difference((Some(0), Some(10)), &[(Some(2), Some(4)), (Some(3), Some(9))], 8), Some(vec![0, 1, 10]));
        assert_eq!(integral_difference((None, None), &[(None, Some(-1)), (Some(1), None)], 8), Some(vec![0]));
        assert_eq!(integral_difference((None, None), &[(Some(1), None)], 8), None);
    }

    #[test]
    fn bridge_tbox_datatype_extension_union_relations() {
        let _test_env = crate::test_env::read();
        let union = "__dt__c__DataUnionOf(xsd:decimal xsd:float xsd:integer xsd:long)";
        assert_eq!(union_member_names(union).unwrap(),
            vec!["__dt__decimal", "__dt__float", "__dt__integer", "__dt__long"]);
        assert_eq!(bridge_tbox_atomic_family(union), Some("union"));
        assert_eq!(bridge_tbox_atomic_family("__dt__long"), Some("decimal"));
        let exact = "__dt__c__DataUnionOf(xsd:decimal xsd:float)";
        assert_eq!(bridge_tbox_atomic_family(exact), Some("union"));
        assert_eq!(bridge_exact_atomic_subsumed("__dt__positiveInteger", exact), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed("__dt__float", exact), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(exact, "__dt__string"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(exact, "__dt__double"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(exact, "__dt__integer"), Some(false));
        let clauses = datatype_relation_clauses(&[exact.to_string(), "__dt__string".to_string()].into_iter().collect(), 8);
        let atom = |name: &str| Atom::Concept(name.into(), Term::Var("x".into()));
        assert!(clauses.iter().any(|clause| clause.body == vec![atom(exact)]
            && clause.head.contains(&atom("__dt__decimal")) && clause.head.contains(&atom("__dt__float"))));
        assert!(clauses.iter().any(|clause| clause.body == vec![atom("__dt__float")] && clause.head == vec![atom(exact)]));
        assert!(bridge_exact_union_cover(exact, &["__dt__decimal", "__dt__float"]));
        assert!(!bridge_exact_union_cover(exact, &["__dt__decimal"]));
    }

    #[test]
    fn bridge_tbox_datatype_extension_uri_xml_and_decimal_values() {
        let _test_env = crate::test_env::read();
        let uri = |text: &str| format!("__dt__val__\"{text}\"^^xsd:anyURI");
        assert_eq!(bridge_tbox_atomic_family(&uri("http://x/a")), Some("anyURI"));
        assert_eq!(bridge_exact_value_equal(&uri("http://x/a"), &uri(" http://x/a ")), Some(false), "XSD 1.1 section 3.3.17.2 identity lexical mapping");
        assert_eq!(bridge_exact_value_equal(&uri("http://x/a"), &uri("http://x/b")), Some(false));
        assert_eq!(bridge_exact_value_equal(&uri("http://x/a"), "__dt__val__\"http://x/a\"^^xsd:string"), Some(false),
            "anyURI and string value spaces are disjoint");
        assert_eq!(bridge_exact_atomic_subsumed(&uri("http://x/a"), "__dt__anyURI"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(&uri("http://x/a"), "__dt__string"), Some(true));
        assert_eq!(datatype_concept_key("rdf:XMLLiteral"), "XMLLiteral");
        assert_eq!(datatype_concept_key("<http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral>"), "XMLLiteral");
        assert_eq!(bridge_tbox_atomic_family("__dt__XMLLiteral"), Some("XMLLiteral"));
        for other in ["__dt__string", "__dt__anyURI", "__dt__integer", "__dt__double", "__dt__boolean"] {
            assert_eq!(bridge_exact_atomic_disjoint("__dt__XMLLiteral", other), Some(true), "{other}");
        }
        assert_eq!(bridge_exact_atomic_subsumed("__dt__XMLLiteral", "__dt__Literal"), Some(true));
        assert_eq!(bridge_tbox_atomic_family("__dt__val__\"be\"^^rdf:XMLLiteral"), Some("XMLLiteral"));
        assert!(bridge_value_identity_key("__dt__val__\"be\"^^rdf:XMLLiteral").is_some());
        assert_eq!(
            bridge_exact_value_equal(
                "__dt__val__\"be\"^^rdf:XMLLiteral",
                "__dt__val__\"for\"^^rdf:XMLLiteral"
            ),
            Some(false)
        );
        assert!(!bridge_tbox_atomic_name("__dt__val__\"<a/>\"^^rdf:XMLLiteral"), "XML values stay opaque");
        let dec = |text: &str| format!("__dt__val__\"{text}\"^^xsd:decimal");
        assert_eq!(bridge_tbox_atomic_family(&dec("1.50")), Some("decimal"));
        assert!(!bridge_tbox_atomic_name(&dec("1.5E2")), "no exponent in the decimal lexical space");
        assert!(!bridge_tbox_atomic_name(&dec(".")));
        assert_eq!(bridge_exact_value_equal(&dec("1.50"), &dec("1.5")), Some(true));
        assert_eq!(bridge_exact_value_equal(&dec("2.0"), "__dt__val__\"2\"^^xsd:integer"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(&dec("1.5"), "__dt__integer"), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(&dec("1.5"), "__dt__decimal"), Some(true));
        // Language-tagged string literals (`"s"@lang` and `rdf:PlainLiteral`).
        let en = "__dt__val__\"hello\"@en";
        let en_upper = "__dt__val__\"hello\"@EN";
        let fr = "__dt__val__\"hello\"@fr";
        let plain_en = "__dt__val__\"hello@en\"^^rdf:PlainLiteral";
        let plain_bare = "__dt__val__\"hello@\"^^rdf:PlainLiteral";
        let bare_str = "__dt__val__\"hello\"^^xsd:string";
        assert_eq!(bridge_tbox_atomic_family(en), Some("langString"));
        assert_eq!(bridge_tbox_atomic_family(plain_en), Some("langString"));
        assert_eq!(bridge_tbox_atomic_family(plain_bare), Some("string"));
        assert!(!bridge_tbox_atomic_name("__dt__val__\"hello\"@"));
        assert_eq!(bridge_value_identity_key(en), bridge_value_identity_key(en_upper));
        assert_eq!(bridge_value_identity_key(en), bridge_value_identity_key(plain_en));
        assert_ne!(bridge_value_identity_key(en), bridge_value_identity_key(fr));
        assert_ne!(bridge_value_identity_key(en), bridge_value_identity_key(bare_str));
        assert_eq!(bridge_value_identity_key(plain_bare), bridge_value_identity_key(bare_str));
        assert_eq!(bridge_exact_value_equal(en, en_upper), Some(true));
        assert_eq!(bridge_exact_value_equal(en, plain_en), Some(true));
        assert_eq!(bridge_exact_value_equal(en, fr), Some(false));
        assert_eq!(bridge_exact_value_equal(en, bare_str), Some(false));
        assert_eq!(bridge_exact_atomic_disjoint(en, "__dt__string"), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(en, "__dt__Literal"), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(plain_bare, "__dt__string"), Some(true));
    }

    #[test]
    fn bridge_tbox_datatype_extension_facet_intersections() {
        let _test_env = crate::test_env::read();
        let both = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:double xsd:maxInclusive \"1000.0\"^^xsd:double) DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double))";
        let single = "__dt__c__DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double xsd:maxInclusive \"1000.0\"^^xsd:double)";
        assert_eq!(bridge_tbox_atomic_family(both), Some("double"));
        assert_eq!(bridge_exact_atomic_subsumed(both, single), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(single, both), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(both, "__dt__val__\"1000.5\"^^xsd:double"), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint(both, "__dt__val__\"NaN\"^^xsd:double"), Some(true));
        let ints = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:integer xsd:minExclusive \"3\"^^xsd:integer) DatatypeRestriction(xsd:integer xsd:maxExclusive \"5\"^^xsd:integer))";
        assert_eq!(bridge_exact_atomic_subsumed("__dt__val__\"4\"^^xsd:integer", ints), Some(true));
        assert_eq!(bridge_exact_atomic_disjoint("__dt__val__\"5\"^^xsd:integer", ints), Some(true));
        let mixed = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:double xsd:minInclusive \"0.0\"^^xsd:double) DatatypeRestriction(xsd:float xsd:minInclusive \"0.0\"^^xsd:float))";
        assert!(!bridge_tbox_atomic_name(mixed));
    }

    #[test]
    fn bridge_tbox_datatype_extension_double_enumerations() {
        let _test_env = crate::test_env::read();
        let one = "__dt__c__DataOneOf(\"1.0\"^^xsd:double)";
        assert_eq!(bridge_tbox_atomic_family(one), Some("finite"));
        assert!(bridge_exact_finite_values(one).is_none(), "the narrow projection map is unchanged");
        assert!(bridge_tbox_finite_cover(one, &["__dt__val__\"1.0\"^^xsd:double"]));
        assert!(bridge_tbox_finite_cover(one, &["__dt__val__\"1\"^^xsd:double"]), "same binary64 value");
        assert!(!bridge_tbox_finite_cover(one, &["__dt__val__\"1\"^^xsd:integer"]), "double is not decimal");
        assert_eq!(bridge_exact_atomic_disjoint(one, "__dt__val__\"0.0\"^^xsd:double"), Some(true));
        assert_eq!(bridge_exact_atomic_subsumed(one, "__dt__double"), Some(true));
    }

    #[test]
    fn bridge_tbox_datatype_extension_decimal_cell_counts() {
        let _test_env = crate::test_env::read();
        let names = ["__dt__integer", "__dt__nonNegativeInteger", "__dt__positiveInteger", "__dt__decimal"];
        let a: Vec<String> = names.iter().map(|n| n.to_string()).collect();
        let b = a.clone();
        let inclusion = move |i: usize, j: usize| i != j && bridge_exact_atomic_subsumed(&a[i], &a[j]) == Some(true);
        let disjoint = move |i: usize, j: usize| bridge_exact_atomic_disjoint(&b[i], &b[j]) == Some(true);
        assert_eq!(bridge_decimal_cells_realizable(&names, &[false; 4], &inclusion, &disjoint, &[], 2, &[]), Some(true));
        // {nonNegativeInteger, integer, decimal} avoiding positiveInteger: only 0.
        assert_eq!(bridge_decimal_cells_realizable(&names, &[false, false, true, false], &inclusion, &disjoint, &[], 2, &[]), Some(false));
        // {decimal} avoiding integer: infinitely many non-integers remain.
        assert_eq!(bridge_decimal_cells_realizable(&names, &[true, false, false, false], &inclusion, &disjoint, &[], 2, &[]), Some(true));
        let digit = "__dt__c__DatatypeRestriction(xsd:int xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"9\"^^xsd:integer)";
        let small = ["__dt__int", digit];
        let a: Vec<String> = small.iter().map(|n| n.to_string()).collect();
        let b = a.clone();
        let inclusion = move |i: usize, j: usize| i != j && bridge_exact_atomic_subsumed(&a[i], &a[j]) == Some(true);
        let disjoint = move |i: usize, j: usize| bridge_exact_atomic_disjoint(&b[i], &b[j]) == Some(true);
        assert_eq!(bridge_decimal_cells_realizable(&small, &[false, true], &inclusion, &disjoint, &[], 2, &[]), Some(true));
        let eight: Vec<String> = (0..8).map(|v| format!("__dt__val__\"{v}\"^^xsd:integer")).collect();
        let eight: Vec<&str> = eight.iter().map(String::as_str).collect();
        assert_eq!(bridge_decimal_cells_realizable(&small, &[false, false], &inclusion, &disjoint, &eight, 2, &[]), Some(true));
        let nine: Vec<String> = (0..9).map(|v| format!("__dt__val__\"{v}\"^^xsd:integer")).collect();
        let nine: Vec<&str> = nine.iter().map(String::as_str).collect();
        assert_eq!(bridge_decimal_cells_realizable(&small, &[false, false], &inclusion, &disjoint, &nine, 2, &[]), Some(false));
    }

    #[test]
    fn bridge_atomic_gate_matches_the_exact_10621_fragment() {
        let _test_env = crate::test_env::read();
        for supported in [
            "__dt__boolean",
            "__dt__dateTime",
            "__dt__decimal",
            "__dt__float",
            "__dt__int",
            "__dt__integer",
            "__dt__nonNegativeInteger",
            "__dt__positiveInteger",
            "__dt__string",
            "__dt__val__\"true\"^^xsd:boolean",
            "__dt__val__\"23\"^^xsd:integer",
            "__dt__val__\"McNeal\"^^xsd:string",
            "__dt__val__\"1.5\"^^xsd:float",
            "__dt__c__DataOneOf(\"true\"^^xsd:boolean \"false\"^^xsd:boolean)",
            "__dt__c__DataOneOf(\"false\"^^xsd:boolean \"true\"^^xsd:boolean)",
        ] {
            assert!(
                bridge_exact_atomic_name(supported),
                "expected exact bridge datatype: {supported}"
            );
        }
        for unsupported in [
            "__dt__opaque",
            "__dt__val__opaque",
            "__dt__val__\"1.5\"^^xsd:double",
            "__dt__c__DataUnionOf(xsd:string xsd:boolean)",
            "__dt__dateTimeStamp",
        ] {
            assert!(
                !bridge_exact_atomic_name(unsupported),
                "unexpected exact bridge datatype: {unsupported}"
            );
        }
        assert_eq!(
            bridge_exact_atomic_subsumed("__dt__positiveInteger", "__dt__nonNegativeInteger"),
            Some(true)
        );
        assert_eq!(
            bridge_exact_atomic_subsumed("__dt__nonNegativeInteger", "__dt__integer"),
            Some(true)
        );
        assert_eq!(
            bridge_exact_atomic_subsumed("__dt__integer", "__dt__decimal"),
            Some(true)
        );
        assert_eq!(
            bridge_exact_atomic_subsumed("__dt__decimal", "__dt__integer"),
            Some(false)
        );
        assert_eq!(
            bridge_exact_atomic_subsumed("__dt__val__\"2\"^^xsd:integer", "__dt__positiveInteger"),
            Some(true)
        );
    }
}

#[cfg(test)]
mod xml_literal_tests {
    use super::*;

    #[test]
    fn canonical_xml_literals_are_values_by_lexical_identity() {
        let _test_env = crate::test_env::read();
        let value = |text: &str| parse_literal(text).unwrap().0;
        assert_eq!(value("\"wèi le\"^^rdf:XMLLiteral"), Val::Xml("wèi le".into()));
        assert_eq!(val_eq(&value("\"<b>x</b>\"^^rdf:XMLLiteral"), &value("\"<b>x</b>\"^^rdf:XMLLiteral")), Some(true));
        assert_eq!(val_eq(&value("\"<b>x</b>\"^^rdf:XMLLiteral"), &value("\"<b>y</b>\"^^rdf:XMLLiteral")), Some(false));
        // A string and an XML value are distinct values.
        assert_eq!(val_eq(&value("\"be\"^^rdf:XMLLiteral"), &value("\"be\"")), Some(false));
        assert_eq!(literal_in_range("\"be\"^^rdf:XMLLiteral", "__dt__XMLLiteral"), Some(true));
        assert_eq!(literal_in_range("\"be\"^^rdf:XMLLiteral", "__dt__string"), Some(false));
        // Markup outside the decided fragment stays opaque.
        assert!(matches!(value("\"<a x='1'>t</a>\"^^rdf:XMLLiteral"), Val::Opaque(_)));
        assert!(matches!(value("\"<a/>\"^^rdf:XMLLiteral"), Val::Opaque(_)));
    }

    #[test]
    fn canonical_form_fragment() {
        let _test_env = crate::test_env::read();
        for text in ["", "be", "a &amp; b &lt; c &gt; d", "\n <i>g<sub>n</sub>\n </i>\n", "x&#xD;y"] {
            assert_eq!(xml_canonical_text(text), Some(true), "{text}");
        }
        for text in ["a > b", "<a/>", "<a >x</a>", "<a>x</a >", "&quot;", "&#65;", "<![CDATA[x]]>", "a\rb"] {
            assert_eq!(xml_canonical_text(text), Some(false), "{text}");
        }
        for text in ["<a x='1'>t</a>", "<p:a xmlns:p='urn:p'></p:a>", "<!--c-->", "<?t d?>"] {
            assert_eq!(xml_canonical_text(text), None, "{text}");
        }
        // Functional-syntax escapes are read before the check.
        assert_eq!(xml_canonical("say \\\"hi\\\""), Some(true));
    }
}

#[cfg(test)]
mod ieee_cells_by_atoms_tests {
    use super::{bridge_exact_atomic_disjoint, bridge_exact_atomic_subsumed, bridge_ieee_cells_by_atoms};

    fn relations(names: &[&str]) -> (impl Fn(usize, usize) -> bool, impl Fn(usize, usize) -> bool) {
        let a: Vec<String> = names.iter().map(|n| n.to_string()).collect();
        let b = a.clone();
        (move |i: usize, j: usize| i != j && bridge_exact_atomic_subsumed(&a[i], &a[j]) == Some(true),
         move |i: usize, j: usize| bridge_exact_atomic_disjoint(&b[i], &b[j]) == Some(true))
    }

    #[test]
    fn cells_of_two_overlapping_float_ranges_decide_every_label() {
        let _test_env = crate::test_env::read();
        // (-INF, 2) and [1, +INF) cut into [-INF, 1), [1, 2), [2, +INF].
        let left = "__dt__c__DatatypeRestriction(xsd:float xsd:maxExclusive \"2.0\"^^xsd:float)";
        let right = "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float)";
        let low = "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"-INF\"^^xsd:float xsd:maxInclusive \"9.9999994e-1\"^^xsd:float)";
        let mid = "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float xsd:maxInclusive \"1.9999999e0\"^^xsd:float)";
        let high = "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"2.0\"^^xsd:float xsd:maxInclusive \"INF\"^^xsd:float)";
        let names = [left, right, low, mid, high];
        let (inclusion, disjoint) = relations(&names);
        let covers = vec![(0, vec![2, 3]), (1, vec![3, 4])];
        assert_eq!(bridge_ieee_cells_by_atoms(&names, &inclusion, &disjoint, &[], 2, &covers), Some(true));
        // Without the covers the two overlapping ranges are not atomic.
        assert_eq!(bridge_ieee_cells_by_atoms(&names, &inclusion, &disjoint, &[], 2, &[]), None);
        // A cover whose head is not atomic does not help.
        assert_eq!(bridge_ieee_cells_by_atoms(&names, &inclusion, &disjoint, &[], 2, &[(0, vec![1]), (1, vec![0])]), None);
    }

    #[test]
    fn a_small_cell_exhausted_by_literals_fails() {
        let _test_env = crate::test_env::read();
        // [1, 1] holds one value; with that value a literal it has none left.
        let point = "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float xsd:maxInclusive \"1.0\"^^xsd:float)";
        let names = [point];
        let (inclusion, disjoint) = relations(&names);
        assert_eq!(bridge_ieee_cells_by_atoms(&names, &inclusion, &disjoint, &[], 1, &[]), Some(true));
        assert_eq!(bridge_ieee_cells_by_atoms(&names, &inclusion, &disjoint, &[], 2, &[]), Some(false));
        let literal = "__dt__val__\"1.0\"^^xsd:float";
        assert_eq!(bridge_ieee_cells_by_atoms(&names, &inclusion, &disjoint, &[literal], 1, &[]), Some(false));
    }
}

#[cfg(test)]
mod decimal_cell_cover_tests {
    use super::bridge_exact_decimal_cell_cover as cover;

    const R4903: &str = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:maxInclusive \"-150\"^^xsd:decimal) DatatypeRestriction(xsd:decimal xsd:minInclusive \"-250\"^^xsd:decimal))";
    const OPEN4903: &str = "__dt__c__DatatypeRestriction(xsd:decimal xsd:minExclusive \"-250\"^^xsd:decimal xsd:maxExclusive \"-150\"^^xsd:decimal)";
    const R11647: &str = "__dt__c__DatatypeRestriction(xsd:decimal xsd:maxExclusive \"12\"^^xsd:integer)";

    #[test]
    fn closed_interval_is_covered_by_its_open_gap_and_endpoints() {
        let _test_env = crate::test_env::read();
        let heads = [OPEN4903, "__dt__val__\"-150\"^^xsd:integer", "__dt__val__\"-250\"^^xsd:integer"];
        assert!(cover(R4903, &heads));
        // Each missing endpoint or the gap leaves a value uncovered.
        assert!(!cover(R4903, &heads[..2]));
        assert!(!cover(R4903, &[heads[0], heads[2]]));
        assert!(!cover(R4903, &heads[1..]));
    }

    #[test]
    fn unbounded_range_is_covered_by_its_cells() {
        let _test_env = crate::test_env::read();
        let heads = [
            "__dt__val__\"0\"^^xsd:integer",
            "__dt__val__\"3\"^^xsd:integer",
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:maxExclusive \"0\"^^xsd:decimal)",
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:minExclusive \"0\"^^xsd:decimal xsd:maxExclusive \"3\"^^xsd:decimal)",
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:minExclusive \"3\"^^xsd:decimal xsd:maxExclusive \"12\"^^xsd:decimal)",
        ];
        assert!(cover(R11647, &heads));
        for skip in 0..heads.len() {
            let fewer: Vec<&str> = heads.iter().enumerate().filter(|(i, _)| *i != skip).map(|(_, h)| *h).collect();
            assert!(!cover(R11647, &fewer), "dropping head {skip} must leave a hole");
        }
    }

    #[test]
    fn integer_band_does_not_cover_the_decimals_of_a_gap() {
        let _test_env = crate::test_env::read();
        // (0, 3) as integers is {1, 2}; the non-integer decimals stay uncovered.
        let range = "__dt__c__DatatypeRestriction(xsd:decimal xsd:minExclusive \"0\"^^xsd:decimal xsd:maxExclusive \"3\"^^xsd:decimal)";
        let ints = "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"2\"^^xsd:integer)";
        let band = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:minExclusive \"0\"^^xsd:decimal xsd:maxExclusive \"3\"^^xsd:decimal) DataComplementOf(xsd:integer))";
        assert!(!cover(range, &[ints]));
        assert!(!cover(range, &[band]));
        // Together, the integers and the non-integer decimal band cover (0, 3).
        assert!(cover(range, &[ints, band]));
        // An integer range is covered by an integral interval of its values.
        let int_range = "__dt__c__DatatypeRestriction(xsd:integer xsd:minExclusive \"0\"^^xsd:integer xsd:maxExclusive \"3\"^^xsd:integer)";
        assert!(cover(int_range, &[ints]));
        assert!(cover(int_range, &["__dt__val__\"1\"^^xsd:integer", "__dt__val__\"2\"^^xsd:integer"]));
        assert!(!cover(int_range, &["__dt__val__\"1\"^^xsd:integer"]));
    }

    #[test]
    fn rational_and_real_strata_are_distinguished_in_covers() {
        let _test_env = crate::test_env::read();
        assert!(!cover("__dt__real", &["__dt__decimal"]));
        assert!(cover("__dt__positiveInteger", &["__dt__decimal"]));
        assert!(!cover("__dt__decimal", &["__dt__integer"]));
        assert!(!cover("__dt__c__DatatypeRestriction(owl:rational xsd:minInclusive \"0\"^^xsd:integer)",
            &["__dt__c__DatatypeRestriction(xsd:decimal xsd:minInclusive \"0\"^^xsd:decimal)"]));

        // STATO/PSDO shape: owl:real[-1, 1] covered by {-1, 0, 1} and owl:real(-1, 1) \ integer.
        let real_unit = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:real xsd:minInclusive \"-1\"^^xsd:integer) DatatypeRestriction(owl:real xsd:maxInclusive \"1\"^^xsd:integer))";
        let real_band = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:real xsd:minExclusive \"-1\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(xsd:integer))";
        let dec_band = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:minExclusive \"-1\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(xsd:integer))";
        let rat_band = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:rational xsd:minExclusive \"-1\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(xsd:integer))";
        let heads = ["__dt__val__\"-1\"^^xsd:integer", "__dt__val__\"0\"^^xsd:integer", "__dt__val__\"1\"^^xsd:integer", real_band];
        assert!(cover(real_unit, &heads));
        for skip in 0..heads.len() {
            let fewer: Vec<&str> = heads.iter().enumerate().filter(|(i, _)| *i != skip).map(|(_, h)| *h).collect();
            assert!(!cover(real_unit, &fewer), "dropping head {skip} must leave a hole");
        }
        // Decimal or rational bands leave irrationals (and non-decimal rationals) uncovered in owl:real.
        assert!(!cover(real_unit, &["__dt__val__\"-1\"^^xsd:integer", "__dt__val__\"0\"^^xsd:integer", "__dt__val__\"1\"^^xsd:integer", dec_band]));
        assert!(!cover(real_unit, &["__dt__val__\"-1\"^^xsd:integer", "__dt__val__\"0\"^^xsd:integer", "__dt__val__\"1\"^^xsd:integer", rat_band]));

        // All four strata split over [0, 1]: Z, D\Z, Q\D, R\Q.
        let real_01 = "__dt__c__DatatypeRestriction(owl:real xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"1\"^^xsd:integer)";
        let dec_01 = "__dt__c__DatatypeRestriction(xsd:decimal xsd:minInclusive \"0\"^^xsd:decimal xsd:maxInclusive \"1\"^^xsd:decimal)";
        let rat_minus_dec = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:rational xsd:minExclusive \"0\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(xsd:decimal))";
        let real_minus_rat = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:real xsd:minExclusive \"0\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(owl:rational))";
        let four = [dec_01, rat_minus_dec, real_minus_rat];
        assert!(cover(real_01, &four));
        assert!(!cover(real_01, &[dec_01, rat_minus_dec]));
        assert!(!cover(real_01, &[dec_01, real_minus_rat]));

        // Non-decimal rational cut 1/3: decimal[0, 1] does not contain 1/3, while owl:rational[0, 1] does.
        let dec_lo = "__dt__c__DatatypeRestriction(xsd:decimal xsd:minExclusive \"0\"^^xsd:decimal xsd:maxExclusive \"1/3\"^^owl:rational)";
        let dec_hi = "__dt__c__DatatypeRestriction(xsd:decimal xsd:minExclusive \"1/3\"^^owl:rational xsd:maxExclusive \"1\"^^xsd:decimal)";
        assert!(cover(dec_01, &["__dt__val__\"0\"^^xsd:integer", dec_lo, dec_hi, "__dt__val__\"1\"^^xsd:integer"]));
        let rat_01 = "__dt__c__DatatypeRestriction(owl:rational xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"1\"^^xsd:integer)";
        let rat_lo = "__dt__c__DatatypeRestriction(owl:rational xsd:minExclusive \"0\"^^xsd:decimal xsd:maxExclusive \"1/3\"^^owl:rational)";
        let rat_hi = "__dt__c__DatatypeRestriction(owl:rational xsd:minExclusive \"1/3\"^^owl:rational xsd:maxExclusive \"1\"^^xsd:decimal)";
        assert!(!cover(rat_01, &["__dt__val__\"0\"^^xsd:integer", rat_lo, rat_hi, "__dt__val__\"1\"^^xsd:integer"]));
        assert!(cover(rat_01, &["__dt__val__\"0\"^^xsd:integer", rat_lo, "__dt__val__\"1/3\"^^owl:rational", rat_hi, "__dt__val__\"1\"^^xsd:integer"]));
    }

    #[test]
    fn non_decimal_rational_literals_and_dense_band_relations() {
        let _test_env = crate::test_env::read();
        let third = "__dt__val__\"1/3\"^^owl:rational";
        let half_rat = "__dt__val__\"3/6\"^^owl:rational";
        let half_dec = "__dt__val__\"0.5\"^^xsd:decimal";
        assert_eq!(super::bridge_tbox_atomic_family(third), Some("decimal"));
        assert_eq!(super::bridge_exact_value_equal(half_rat, half_dec), Some(true));
        assert_eq!(super::bridge_exact_atomic_subsumed(third, "__dt__decimal"), Some(false));
        assert_eq!(super::bridge_exact_atomic_disjoint(third, "__dt__decimal"), Some(true));
        assert_eq!(super::bridge_exact_atomic_subsumed(third, "__dt__rational"), Some(true));
        assert_eq!(super::bridge_exact_atomic_subsumed(third, "__dt__real"), Some(true));
        assert_eq!(super::bridge_exact_atomic_subsumed(half_rat, "__dt__decimal"), Some(true));

        let real_band = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:real xsd:minExclusive \"-1\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(xsd:integer))";
        let dec_band = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:minExclusive \"-1\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(xsd:integer))";
        let real_unit = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:real xsd:minInclusive \"-1\"^^xsd:integer) DatatypeRestriction(owl:real xsd:maxInclusive \"1\"^^xsd:integer))";
        assert_eq!(super::bridge_tbox_atomic_family(real_band), Some("decimal"));
        assert_eq!(super::bridge_exact_atomic_subsumed(real_band, real_unit), Some(true));
        assert_eq!(super::bridge_exact_atomic_subsumed(dec_band, real_band), Some(true));
        assert_eq!(super::bridge_exact_atomic_subsumed(real_band, dec_band), Some(false));
        assert_eq!(super::bridge_exact_atomic_disjoint(real_band, "__dt__integer"), Some(true));
        assert_eq!(super::bridge_exact_atomic_disjoint(real_band, "__dt__float"), Some(true));
        assert_eq!(super::bridge_exact_atomic_disjoint(real_band, "__dt__double"), Some(true));
        assert_eq!(super::bridge_decimal_free_capacity(real_band, &["__dt__val__\"0.5\"^^xsd:decimal"]), Some(u128::MAX));
    }

    #[test]
    fn exact_rat_comparison_and_facet_tightening_never_overflow() {
        let _test_env = crate::test_env::read();
        use super::*;
        // Cross-product > i128::MAX (~4e38 > 1.7e38) must compare exactly.
        let small = Rat::new(1, 20_000_000_000_000_000_001).unwrap();
        let big = Rat::new(20_000_000_000_000_000_000, 1).unwrap();
        assert_eq!(rat_cmp(&small, &big), Some(std::cmp::Ordering::Less));
        assert_eq!(rat_cmp(&big, &small), Some(std::cmp::Ordering::Greater));
        assert_eq!(small.lt(&big), Some(true));
        assert_eq!(big.lt(&small), Some(false));

        let neg_small = Rat::new(-1, 20_000_000_000_000_000_001).unwrap();
        let neg_big = Rat::new(-20_000_000_000_000_000_000, 1).unwrap();
        assert_eq!(rat_cmp(&neg_big, &neg_small), Some(std::cmp::Ordering::Less));
        assert_eq!(rat_cmp(&neg_small, &neg_big), Some(std::cmp::Ordering::Greater));

        // Extremes near i128::MAX / i128::MIN.
        let huge_pos = Rat::new(i128::MAX, 1).unwrap();
        let huge_neg = Rat::new(i128::MIN, 1).unwrap();
        let tiny_pos = Rat::new(1, i128::MAX).unwrap();
        let tiny_neg = Rat::new(-1, i128::MAX).unwrap();
        assert_eq!(rat_cmp(&huge_neg, &tiny_neg), Some(std::cmp::Ordering::Less));
        assert_eq!(rat_cmp(&tiny_neg, &tiny_pos), Some(std::cmp::Ordering::Less));
        assert_eq!(rat_cmp(&tiny_pos, &huge_pos), Some(std::cmp::Ordering::Less));

        // Reproducers D1a, D1b, D1d, D1e: tighter_min / tighter_max keep the tighter bound.
        for empty_range in [
            "DatatypeRestriction(owl:real xsd:minInclusive \"1/20000000000000000001\"^^owl:rational xsd:minInclusive \"20000000000000000000/1\"^^owl:rational xsd:maxInclusive \"10\"^^xsd:integer)",
            "DatatypeRestriction(owl:real xsd:maxInclusive \"-1/20000000000000000001\"^^owl:rational xsd:maxInclusive \"-20000000000000000000/1\"^^owl:rational xsd:minInclusive \"-10\"^^xsd:integer)",
            "DatatypeRestriction(xsd:decimal xsd:minInclusive \"0.00000000000000000001\"^^xsd:decimal xsd:minInclusive \"20000000000000000000\"^^xsd:decimal xsd:maxInclusive \"10\"^^xsd:decimal)",
            "DatatypeRestriction(xsd:unsignedLong xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"0.00000000000000000001\"^^xsd:decimal)",
        ] {
            let parsed = parse_complex(empty_range);
            assert_eq!(range_size(&parsed), Some(0), "expected empty range: {empty_range}");
        }

        // Wide signed span across 0 must not overflow `i128` subtraction.
        let wide_int = parse_complex(
            "DatatypeRestriction(xsd:integer xsd:minInclusive \"-100000000000000000000000000000000000000\"^^xsd:integer xsd:maxInclusive \"100000000000000000000000000000000000000\"^^xsd:integer)",
        );
        assert_eq!(
            range_size(&wide_int),
            Some(200_000_000_000_000_000_000_000_000_000_000_000_001u128)
        );
    }

    #[test]
    fn i128_min_parsing_cell_roundtrip_and_capacity_are_exact() {
        let _test_env = crate::test_env::read();
        use super::*;
        let min_s = i128::MIN.to_string();
        let neg_max_s = (-i128::MAX).to_string();
        let max_s = i128::MAX.to_string();
        assert_eq!(parse_decimal(&min_s), Some(Rat::from_int(i128::MIN)));
        assert_eq!(parse_decimal(&neg_max_s), Some(Rat::from_int(-i128::MAX)));
        assert_eq!(parse_decimal(&max_s), Some(Rat::from_int(i128::MAX)));
        assert_eq!(parse_decimal("170141183460469231731687303715884105728"), None);
        assert_eq!(parse_decimal("-170141183460469231731687303715884105729"), None);
        assert_eq!(parse_decimal("-0"), Some(Rat::from_int(0)));
        assert_eq!(
            parse_decimal("-17014118346046923173168730371588410572.8"),
            Rat::new(-(1i128 << 126), 5)
        );
        assert_eq!(parse_rational_fraction(&format!("{min_s}/1")), Some(Rat::from_int(i128::MIN)));
        assert_eq!(parse_rational_fraction(&format!("{min_s}/2")), Some(Rat::from_int(-(1i128 << 126))));
        assert_eq!(parse_rational_fraction("170141183460469231731687303715884105728/1"), None);

        // Integral cell at `None..=i128::MIN` round-trips cleanly inside the decided fragment.
        let min_cell = integral_cell_name(None, Some(i128::MIN));
        assert!(synthesized_name_valid(&min_cell));
        assert!(integral_cell_denotes(&min_cell, (None, Some(i128::MIN))));
        assert!(!integral_cell_denotes(&min_cell, (None, Some(-i128::MAX))));
        assert!(!synthesized_name_valid(
            "__dt__c__DatatypeRestriction(xsd:integer xsd:maxInclusive \"-170141183460469231731687303715884105729\"^^xsd:integer)"
        ));

        // `decimal_interval_capacity` at i128::MIN / i128::MAX boundaries.
        let lt_min = DecimalInterval {
            strata: STRATUM_INT,
            lo: None,
            hi: Some((Rat::from_int(i128::MIN), false)),
        };
        assert_eq!(decimal_interval_capacity(&lt_min, &[]), Some((u128::MAX, 0)));
        let gt_max = DecimalInterval {
            strata: STRATUM_INT,
            lo: Some((Rat::from_int(i128::MAX), false)),
            hi: None,
        };
        assert_eq!(decimal_interval_capacity(&gt_max, &[]), Some((u128::MAX, 0)));
        let empty_max = DecimalInterval {
            strata: STRATUM_INT,
            lo: Some((Rat::from_int(i128::MAX), false)),
            hi: Some((Rat::from_int(i128::MAX), true)),
        };
        assert_eq!(decimal_interval_capacity(&empty_max, &[]), Some((0, 0)));

        // `integral_difference` handles exact i128::MIN / i128::MAX endpoints without spurious overflow.
        assert_eq!(
            integral_difference(
                (Some(i128::MIN), Some(i128::MIN + 10)),
                &[(Some(i128::MIN), Some(i128::MIN + 10))],
                0,
            ),
            Some(vec![])
        );
        assert_eq!(
            integral_difference(
                (Some(i128::MAX - 10), Some(i128::MAX)),
                &[(Some(i128::MAX - 10), Some(i128::MAX))],
                0,
            ),
            Some(vec![])
        );
        // Unbounded below with cut at i128::MIN still detects missing (-inf, i128::MIN - 1].
        assert_eq!(
            integral_difference((None, Some(0)), &[(Some(i128::MIN), Some(0))], 0),
            None
        );
    }

    #[test]
    fn bridge_string_lang_helpers_and_builtin_intersection_size() {
        use super::{
            bridge_exact_string_cell_cover, bridge_string_cells_realizable,
            bridge_string_free_capacity, bridge_tbox_atomic_family,
            exact_builtin_ranges_intersection_size,
        };
        let _test_env = crate::test_env::read();
        let max10k = "__dt__c__DatatypeRestriction(xsd:string xsd:maxLength \"10000\"^^xsd:integer)";
        let empty = "__dt__c__DatatypeRestriction(xsd:string xsd:minLength \"5\"^^xsd:integer xsd:maxLength \"3\"^^xsd:integer)";
        let len0 = "__dt__c__DatatypeRestriction(xsd:string xsd:length \"0\"^^xsd:integer)";
        let min1 = "__dt__c__DatatypeRestriction(xsd:string xsd:minLength \"1\"^^xsd:integer)";
        let pat_ab = "__dt__c__DatatypeRestriction(xsd:string xsd:pattern \"a|b\")";
        let empty_val = "__dt__val__\"\"^^xsd:string";
        let a_val = "__dt__val__\"a\"^^xsd:string";
        let b_val = "__dt__val__\"b\"^^xsd:string";

        assert_eq!(bridge_tbox_atomic_family(max10k), Some("string"));
        assert_eq!(bridge_tbox_atomic_family(empty), Some("string"));
        assert_eq!(bridge_string_free_capacity(max10k, &[]), Some(u128::MAX));
        assert_eq!(bridge_string_free_capacity(empty, &[]), Some(0));
        assert_eq!(bridge_string_free_capacity(len0, &[]), Some(1));
        assert_eq!(bridge_string_free_capacity(len0, &[empty_val]), Some(0));
        assert_eq!(bridge_string_free_capacity(pat_ab, &[a_val]), Some(1));

        // Exact string cell covers (empty, singleton, union).
        assert!(bridge_exact_string_cell_cover(empty, &[]));
        assert!(!bridge_exact_string_cell_cover(len0, &[]));
        assert!(bridge_exact_string_cell_cover(len0, &[empty_val]));
        assert!(bridge_exact_string_cell_cover(pat_ab, &[a_val, b_val]));
        assert!(!bridge_exact_string_cell_cover(pat_ab, &[a_val]));

        // `xsd:string \ minLength(1) = {""}` has only 1 value, so required=2 MUST fail!
        let inc = |i: usize, j: usize| i == j || (i == 1 && j == 0);
        let disj = |_: usize, _: usize| false;
        assert_eq!(
            bridge_string_cells_realizable(
                &["__dt__string", min1],
                &[false, true],
                &inc,
                &disj,
                &[],
                2,
                &[],
            ),
            Some(false)
        );
        // With `maxLength 10000`, `xsd:string \ maxLength(10000)` is infinite -> realizable!
        assert_eq!(
            bridge_string_cells_realizable(
                &["__dt__string", max10k],
                &[false, true],
                &inc,
                &disj,
                &[],
                2,
                &[],
            ),
            Some(true)
        );
        // Built-in OWL 2 range intersection size helper (for `private_data_expr`).
        assert_eq!(
            exact_builtin_ranges_intersection_size(&[
                "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#string> <http://www.w3.org/2001/XMLSchema#minLength> \"1\"^^xsd:integer <http://www.w3.org/2001/XMLSchema#maxLength> \"300\"^^xsd:integer)".into()
            ]),
            Some(u128::MAX)
        );
        // XSD `\d` matches all Unicode decimal digits (`\p{Nd}`, 770 chars), while
        // ASCII `[0-9]{8}` has exactly 10^8 = 100,000,000 strings.
        assert_eq!(
            exact_builtin_ranges_intersection_size(&[
                "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#string> <http://www.w3.org/2001/XMLSchema#pattern> \"[0-9]{8}\")".into()
            ]),
            Some(100_000_000)
        );
        assert_eq!(
            exact_builtin_ranges_intersection_size(&[
                "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#string> <http://www.w3.org/2001/XMLSchema#pattern> \"\\\\d{8}\")".into()
            ]),
            Some(770u128.pow(8))
        );
        assert_eq!(
            exact_builtin_ranges_intersection_size(&[
                "<http://www.w3.org/2001/XMLSchema#boolean>".into()
            ]),
            Some(2)
        );
        assert_eq!(
            exact_builtin_ranges_intersection_size(&[
                "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#string> <http://www.w3.org/2001/XMLSchema#minLength> \"5\"^^xsd:integer <http://www.w3.org/2001/XMLSchema#maxLength> \"3\"^^xsd:integer)".into()
            ]),
            Some(0)
        );
    }
}

pub(crate) mod ieee_thresholds;
pub(crate) mod numeric_cells;
pub(crate) mod time;
pub(crate) mod extent;
pub(crate) mod simplify;
pub(crate) mod vocabulary;
pub(crate) mod strlang;
