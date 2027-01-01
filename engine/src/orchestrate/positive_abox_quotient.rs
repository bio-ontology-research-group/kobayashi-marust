//! Fail-closed streaming quotient for large positive EL ABoxes.
//!
//! OWL has no unique-name assumption.  In the nominal-free positive EL
//! fragment, mapping every source individual to one representative produces a
//! homomorphic over-approximation of the ABox.  If that stronger ABox is
//! consistent, the original is consistent; positive ABox facts do not change
//! the named TBox taxonomy.  We publish only after the normal frontend has
//! independently recognized its positive-EL-ABox certificate.  A quotient
//! clash therefore means "defer", never "inconsistent".

use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::Path;

use super::tmpfile::TempPath;
use super::OrchestrateError;

const MIN_SOURCE_BYTES: u64 = 30_000_000;
pub(super) const MERGED_IRI: &str = "urn:km:positive-abox-quotient";
const MERGED: &str = "<urn:km:positive-abox-quotient>";
const SAMPLE_BYTES: usize = 1 << 20;
const ABOX_TOKENS: &[&[u8]] = &[
    b"ClassAssertion(",
    b"ObjectPropertyAssertion(",
    b"SameIndividual(",
    b"DifferentIndividuals(",
];
const UNSAFE_SOURCE_KEYWORDS: &[&str] = &[
    "ObjectUnionOf",
    "ObjectComplementOf",
    "ObjectAllValuesFrom",
    "ObjectMinCardinality",
    "ObjectMaxCardinality",
    "ObjectExactCardinality",
    "ObjectOneOf",
    "ObjectHasValue",
    "ObjectHasSelf",
    "FunctionalObjectProperty",
    "InverseFunctionalObjectProperty",
    "AsymmetricObjectProperty",
    "IrreflexiveObjectProperty",
    "ReflexiveObjectProperty",
    "DisjointObjectProperties",
    "DisjointClasses",
    "EquivalentClasses",
    "NegativeObjectPropertyAssertion",
    "DataPropertyAssertion",
    "NegativeDataPropertyAssertion",
    "DataSomeValuesFrom",
    "DataAllValuesFrom",
    "DataHasValue",
    "DataMinCardinality",
    "DataMaxCardinality",
    "DataExactCardinality",
    "HasKey",
    "DLSafeRule",
    "Import",
    "bottomObjectProperty",
    "bottomDataProperty",
    "topObjectProperty",
    "topDataProperty",
    "owl:Nothing",
    "owl#Nothing",
];

const DENSE_ABOX_TOKENS: usize = 256;

/// Cheap source-feature gate: at least `DENSE_ABOX_TOKENS` positive ABox
/// axioms anywhere in the source. The count is taken over the whole file, so
/// it does not depend on where the assertions stand (issue #16); every source
/// the earlier middle-window test admitted is admitted. A rejection merely
/// keeps the established complete path.
fn looks_like_dense_abox(path: &Path) -> std::io::Result<bool> {
    let enough = |hits: &[usize]| hits.iter().sum::<usize>() >= DENSE_ABOX_TOKENS;
    Ok(enough(&super::abox_quotient::count_tokens(path, ABOX_TOKENS, &enough)?))
}

/// The gate of 2.1.5 and earlier (one window in the middle of the file), kept
/// only to report under `KM_TIMING` where the whole-file gate decides
/// differently.
fn middle_window_looked_dense(path: &Path, bytes: u64) -> std::io::Result<bool> {
    let mut file = File::open(path)?;
    let sample_len = SAMPLE_BYTES.min(bytes as usize);
    let start = bytes.saturating_sub(sample_len as u64) / 2;
    file.seek(SeekFrom::Start(start))?;
    let mut sample = vec![0; sample_len];
    file.read_exact(&mut sample)?;
    let lines = sample.iter().filter(|&&byte| byte == b'\n').count();
    let abox = ABOX_TOKENS
        .iter()
        .map(|token| {
            sample
                .windows(token.len())
                .filter(|window| *window == *token)
                .count()
        })
        .sum::<usize>();
    Ok(abox >= DENSE_ABOX_TOKENS && abox * 2 >= lines.max(1))
}

/// First pass that rejects constructors outside the deliberately narrow
/// positive-EL source contract before allocating assertion dictionaries or
/// invoking the full frontend on a quotient. The ordinary pipeline supports
/// many of these constructors; rejection here means only that this shortcut
/// does not apply.
fn source_could_be_positive_el(path: &Path) -> std::io::Result<bool> {
    let mut reader = BufReader::with_capacity(1 << 20, File::open(path)?);
    let mut line = String::new();
    while reader.read_line(&mut line)? != 0 {
        // Line-level fast screen: reject if any unsafe keyword appears anywhere
        // on the line (including multi-line `Keyword\n(`), failing closed to
        // the full parser.
        if UNSAFE_SOURCE_KEYWORDS.iter().any(|kw| line.contains(kw)) {
            return Ok(false);
        }
        line.clear();
    }
    Ok(true)
}

#[derive(Default)]
struct Identities {
    ids: HashMap<String, usize>,
    parent: Vec<usize>,
    rank: Vec<u8>,
    different: Vec<Vec<usize>>,
}

impl Identities {
    fn id(&mut self, name: &str) -> usize {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let id = self.parent.len();
        self.ids.insert(name.to_owned(), id);
        self.parent.push(id);
        self.rank.push(0);
        id
    }

    fn root(&mut self, id: usize) -> usize {
        let parent = self.parent[id];
        if parent != id {
            let root = self.root(parent);
            self.parent[id] = root;
        }
        self.parent[id]
    }

    fn union(&mut self, left: usize, right: usize) {
        let mut left = self.root(left);
        let mut right = self.root(right);
        if left == right {
            return;
        }
        if self.rank[left] < self.rank[right] {
            std::mem::swap(&mut left, &mut right);
        }
        self.parent[right] = left;
        if self.rank[left] == self.rank[right] {
            self.rank[left] += 1;
        }
    }

    fn consistent(&mut self) -> bool {
        let groups = std::mem::take(&mut self.different);
        for group in groups {
            let mut roots = HashSet::with_capacity(group.len());
            for id in group {
                if !roots.insert(self.root(id)) {
                    return false;
                }
            }
        }
        true
    }
}

/// One full IRI or blank node, and nothing else: `<b>)SameIndividual(<c>` also
/// starts and ends like an IRI.
fn individual(token: &str) -> bool {
    let name = match token.strip_prefix('<') {
        Some(rest) => rest.strip_suffix('>'),
        None => token.strip_prefix("_:"),
    };
    name.is_some_and(|name| !name.is_empty() && !name.contains(['<', '>', '"']))
        && (token.starts_with('<') || !token.contains(['(', ')']))
}

/// `line` is exactly one axiom whose last argument is `last`. A second axiom on
/// the line, or a comment, would otherwise be taken for a part of the first.
fn one_axiom_ending_in(line: &str, last: &str) -> bool {
    let (mut depth, mut closed) = (0usize, false);
    let (mut before, mut previous) = ("", "");
    for token in crate::frontend::sexpr::tokens(line) {
        if closed {
            return false;
        }
        match token {
            "(" => depth += 1,
            ")" => {
                let Some(outer) = depth.checked_sub(1) else {
                    return false;
                };
                depth = outer;
                closed = depth == 0;
            }
            _ => {}
        }
        before = previous;
        previous = token;
    }
    closed && before == last
}

fn identity_args<'a>(line: &'a str, constructor: &str) -> Option<Vec<&'a str>> {
    let body = line
        .strip_prefix(constructor)?
        .strip_prefix('(')?
        .strip_suffix(')')?;
    let args: Vec<_> = body.split_ascii_whitespace().collect();
    (args.len() >= 2 && args.iter().all(|arg| individual(arg))).then_some(args)
}

fn rewrite_class_assertion(line: &str) -> Option<String> {
    let body = line.strip_prefix("ClassAssertion(")?.strip_suffix(')')?;
    let split = body.rfind(char::is_whitespace)?;
    let (class, source_individual) = body.split_at(split);
    let source_individual = source_individual.trim();
    if class.is_empty()
        || !individual(source_individual)
        || !one_axiom_ending_in(line, source_individual)
    {
        return None;
    }
    Some(format!("ClassAssertion({class} {MERGED})"))
}

fn rewrite_role_assertion(line: &str) -> Option<String> {
    let body = line
        .strip_prefix("ObjectPropertyAssertion(")?
        .strip_suffix(')')?;
    // The target family uses named roles.  Reject inverse expressions here;
    // the full fallback remains available for every rejected source.
    let args: Vec<_> = body.split_ascii_whitespace().collect();
    if args.len() != 3 || !individual(args[0]) || !individual(args[1]) || !individual(args[2]) {
        return None;
    }
    Some(format!(
        "ObjectPropertyAssertion({} {MERGED} {MERGED})",
        args[0]
    ))
}

/// An ABox axiom that this rewrite merges, or `Ontology`, occurs as a token.
fn names_abox_axiom(line: &str) -> bool {
    crate::frontend::sexpr::tokens(line).any(|token| {
        matches!(
            token,
            "Ontology"
                | "ClassAssertion"
                | "ObjectPropertyAssertion"
                | "SameIndividual"
                | "DifferentIndividuals"
        )
    })
}

/// End of a string literal whose opening quote is before `text`.
fn string_end(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return Some(i + 1),
            _ => i += 1,
        }
    }
    None
}

/// `text` ends inside a string literal that goes on in the next line.
fn leaves_string_open(text: &str) -> bool {
    crate::frontend::sexpr::tokens(text)
        .last()
        .and_then(|token| token.strip_prefix('"'))
        .is_some_and(|rest| string_end(rest).is_none())
}

/// Build a smaller ontology or return `None` without changing semantics of the
/// ordinary path.  Input must have exactly one complete top-level axiom per
/// line; this is deliberately stricter than the OWL functional-syntax parser.
pub(super) fn try_build(path: &Path) -> Result<Option<TempPath>, OrchestrateError> {
    let source_bytes = path.metadata()?.len();
    if !cfg!(test) {
        if source_bytes < MIN_SOURCE_BYTES {
            return Ok(None);
        }
        let admitted = looks_like_dense_abox(path)?;
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!(
                "KM_TIMING positive ABox quotient gate: whole-file={admitted} window-of-2.1.5={}",
                middle_window_looked_dense(path, source_bytes)?
            );
        }
        if !admitted || !source_could_be_positive_el(path)? {
            return Ok(None);
        }
    }
    let input = BufReader::with_capacity(1 << 20, File::open(path)?);
    let output_path = TempPath::new(".positive-abox-quotient.ofn");
    let mut output = BufWriter::with_capacity(1 << 20, File::create(output_path.path())?);
    let mut identities = Identities::default();
    let mut class_assertions = HashSet::new();
    let mut role_assertions = HashSet::new();
    let mut saw_class = false;
    let mut saw_ontology = false;
    let mut closed = false;
    let mut in_string = false;

    for line in input.lines() {
        let line = line?;
        if in_string {
            // Text of a literal, not axioms: a line such as `ClassAssertion(..)`
            // here must not count as already written.
            if line.contains(MERGED_IRI) {
                return Ok(None);
            }
            if let Some(end) = string_end(&line) {
                if names_abox_axiom(&line[end..]) {
                    return Ok(None);
                }
                in_string = leaves_string_open(&line[end..]);
            }
            writeln!(output, "{line}")?;
            continue;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            writeln!(output)?;
            continue;
        }
        if closed {
            return Ok(None);
        }
        if trimmed.contains(MERGED_IRI) {
            return Ok(None);
        }
        if trimmed.starts_with("Ontology(") {
            // An assertion on this line would be neither merged nor counted.
            if saw_ontology || names_abox_axiom(&trimmed["Ontology".len()..]) {
                return Ok(None);
            }
            saw_ontology = true;
            in_string = leaves_string_open(trimmed);
            writeln!(output, "{line}")?;
        } else if trimmed == ")" {
            closed = true;
            writeln!(output, "{line}")?;
        } else if trimmed.starts_with("ClassAssertion(") {
            let Some(rewritten) = rewrite_class_assertion(trimmed) else {
                return Ok(None);
            };
            saw_class = true;
            if class_assertions.insert(rewritten.clone()) {
                writeln!(output, "{rewritten}")?;
            }
        } else if trimmed.starts_with("ObjectPropertyAssertion(") {
            let Some(rewritten) = rewrite_role_assertion(trimmed) else {
                return Ok(None);
            };
            if role_assertions.insert(rewritten.clone()) {
                writeln!(output, "{rewritten}")?;
            }
        } else if trimmed.starts_with("SameIndividual(") {
            let Some(args) = identity_args(trimmed, "SameIndividual") else {
                return Ok(None);
            };
            let first = identities.id(args[0]);
            for arg in &args[1..] {
                let next = identities.id(arg);
                identities.union(first, next);
            }
        } else if trimmed.starts_with("DifferentIndividuals(") {
            let Some(args) = identity_args(trimmed, "DifferentIndividuals") else {
                return Ok(None);
            };
            let group = args.into_iter().map(|arg| identities.id(arg)).collect();
            identities.different.push(group);
        } else {
            // Decline the strict one-line-per-axiom quotient if an ABox or
            // Ontology keyword appears as a token (including spaced `Keyword (`
            // or multi-line `Keyword\n(`) so an unmerged assertion is never
            // copied verbatim alongside merged ones.
            if names_abox_axiom(trimmed) {
                return Ok(None);
            }
            in_string = leaves_string_open(trimmed);
            // Preserve TBox/RBox/declarations/header material byte-for-byte.
            // Any other semantic ABox constructor remains present, causing the
            // normal frontend certificate checked by the caller to refuse.
            writeln!(output, "{line}")?;
        }
    }
    output.flush()?;
    if !saw_ontology || !closed || !saw_class || !identities.consistent() {
        return Ok(None);
    }
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        let mut by_root: std::collections::BTreeMap<usize, Vec<String>> =
            std::collections::BTreeMap::new();
        let names_and_ids: Vec<(String, usize)> = identities
            .ids
            .iter()
            .map(|(k, &v)| (k.trim_start_matches('<').trim_end_matches('>').to_string(), v))
            .collect();
        for (iri, id) in names_and_ids {
            let r = identities.root(id);
            by_root.entry(r).or_default().push(iri);
        }
        let mut comps: Vec<Vec<String>> = by_root.into_values().collect();
        for c in &mut comps {
            c.sort();
            c.dedup();
        }
        super::model_export::record_positive_abox_quotient_components(comps);
    }
    Ok(Some(output_path))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn rewrites_nested_class_and_named_role_assertions() {
        let _test_env = crate::test_env::write();
        assert_eq!(
            rewrite_class_assertion("ClassAssertion(ObjectSomeValuesFrom(<r> ObjectIntersectionOf(<A> <B>)) <i>)").as_deref(),
            Some("ClassAssertion(ObjectSomeValuesFrom(<r> ObjectIntersectionOf(<A> <B>)) <urn:km:positive-abox-quotient>)")
        );
        assert_eq!(
            rewrite_role_assertion("ObjectPropertyAssertion(<r> <a> <b>)").as_deref(),
            Some("ObjectPropertyAssertion(<r> <urn:km:positive-abox-quotient> <urn:km:positive-abox-quotient>)")
        );
    }

    #[test]
    fn identity_union_detects_nary_difference_clash() {
        let _test_env = crate::test_env::write();
        let mut ids = Identities::default();
        let a = ids.id("<a>");
        let b = ids.id("<b>");
        let c = ids.id("<c>");
        ids.union(a, b);
        ids.different.push(vec![a, b, c]);
        assert!(!ids.consistent());
    }

    #[test]
    fn malformed_or_inverse_role_assertions_decline() {
        let _test_env = crate::test_env::write();
        assert!(
            rewrite_role_assertion("ObjectPropertyAssertion(ObjectInverseOf(<r>) <a> <b>)")
                .is_none()
        );
        assert!(rewrite_class_assertion("ClassAssertion(<A>)").is_none());
    }

    #[test]
    fn dense_abox_sample_gate_separates_tbox_text() {
        let _test_env = crate::test_env::write();
        let dense = TempPath::new(".dense.ofn");
        let tbox = TempPath::new(".tbox.ofn");
        fs::write(dense.path(), "ClassAssertion(<A> <a>)\n".repeat(300)).unwrap();
        fs::write(tbox.path(), "SubClassOf(<A> <B>)\n".repeat(300)).unwrap();
        assert!(looks_like_dense_abox(dense.path()).unwrap());
        assert!(!looks_like_dense_abox(tbox.path()).unwrap());
    }

    /// Issue #16: the gate must not depend on where the assertions stand. The
    /// window of 2.1.5 sees them only in the middle of the file.
    #[test]
    fn dense_abox_gate_does_not_depend_on_axiom_order() {
        let _test_env = crate::test_env::write();
        let abox = "ClassAssertion(<A> <a>)\n".repeat(60_000);
        let tbox = "SubClassOf(<A> <B>)\n".repeat(200_000);
        assert!(tbox.len() > 3 * SAMPLE_BYTES);
        let half = tbox.len() / 2;
        for (name, text, window) in [
            ("first", format!("{abox}{tbox}"), false),
            ("middle", format!("{}{abox}{}", &tbox[..half], &tbox[half..]), true),
            ("last", format!("{tbox}{abox}"), false),
        ] {
            let file = TempPath::new(".order.ofn");
            fs::write(file.path(), &text).unwrap();
            assert!(looks_like_dense_abox(file.path()).unwrap(), "{name}");
            assert_eq!(
                middle_window_looked_dense(file.path(), text.len() as u64).unwrap(),
                window,
                "{name}: the window of 2.1.5"
            );
        }
    }

    #[test]
    fn source_precheck_rejects_expressive_and_data_axioms() {
        let _test_env = crate::test_env::write();
        for axiom in [
            "SubClassOf(<A> ObjectAllValuesFrom(<r> <B>))",
            "EquivalentClasses(<A> <B>)",
            "FunctionalObjectProperty(<r>)",
            "DataPropertyAssertion(<p> <a> \"x\")",
        ] {
            let source = TempPath::new(".unsafe.ofn");
            fs::write(source.path(), format!("Ontology(\n{axiom}\n)\n")).unwrap();
            assert!(
                !source_could_be_positive_el(source.path()).unwrap(),
                "{axiom}"
            );
        }
    }

    #[test]
    fn complete_source_is_deduplicated_and_quotiented() {
        let _test_env = crate::test_env::write();
        let source = TempPath::new(".source.ofn");
        fs::write(
            source.path(),
            "Prefix(:=<http://e/>)\nOntology(\n\
             Declaration(Class(<http://e/A>))\n\
             ClassAssertion(<http://e/A> <http://e/a>)\n\
             ClassAssertion(<http://e/A> <http://e/b>)\n\
             ObjectPropertyAssertion(<http://e/r> <http://e/a> <http://e/b>)\n\
             ObjectPropertyAssertion(<http://e/r> <http://e/b> <http://e/a>)\n\
             SameIndividual(<http://e/a> <http://e/c>)\n\
             DifferentIndividuals(<http://e/a> <http://e/b>)\n)\n",
        )
        .unwrap();
        let quotient = try_build(source.path()).unwrap().expect("safe quotient");
        let text = fs::read_to_string(quotient.path()).unwrap();
        assert_eq!(text.matches("ClassAssertion(").count(), 1);
        assert_eq!(text.matches("ObjectPropertyAssertion(").count(), 1);
        assert!(!text.contains("SameIndividual("));
        assert!(!text.contains("DifferentIndividuals("));
        assert_eq!(text.matches(MERGED).count(), 3);
    }

    /// Two axioms on a line: the second one was changed (`<A> ⊑ <B>` became
    /// `<A> ⊑ <urn:km:positive-abox-quotient>`) or not seen, and its
    /// consequences, or the inconsistency, were lost.
    #[test]
    fn a_line_with_more_than_one_axiom_declines() {
        let _test_env = crate::test_env::write();
        for body in [
            "Ontology(\nClassAssertion(<A> <a>) SubClassOf(<A> <B>)\n)\n",
            "Ontology(\nClassAssertion(<A> <a>)SubClassOf(<A> <B>)\n)\n",
            "Ontology(\nClassAssertion(<A> <a>) DifferentIndividuals(<a> <b>)\nSameIndividual(<a> <b>)\n)\n",
            "Ontology(\nClassAssertion(<A> <a>) # SubClassOf(<A> <B>)\n)\n",
            "Ontology(<o> SameIndividual(<a> <b>)\nClassAssertion(<A> <a>)\nDifferentIndividuals(<a> <b>)\n)\n",
            "Ontology(\nClassAssertion(<A> <a>)\nSameIndividual(<a> <b>)SameIndividual(<c> <d>)\n)\n",
            "Ontology(\nClassAssertion(<A> <a>)\nSameIndividual(_:a _:b)SameIndividual(_:c _:d)\n)\n",
            "Ontology(\nClassAssertion(<A> <a>)\nObjectPropertyAssertion(<r> <a>)SameIndividual(<a> <b>)\n)\n",
        ] {
            let source = TempPath::new(".source.ofn");
            fs::write(source.path(), body).unwrap();
            assert!(try_build(source.path()).unwrap().is_none(), "{body}");
        }
        assert!(rewrite_class_assertion(
            "ClassAssertion(Annotation(<c> \") (\") <A> <http://e/a_(b)>)"
        )
        .is_some());
    }

    /// The line inside the literal was taken for an assertion, and the real one
    /// after it was left out as a repetition.
    #[test]
    fn a_line_inside_a_string_is_not_an_axiom() {
        let _test_env = crate::test_env::write();
        let source = TempPath::new(".source.ofn");
        fs::write(source.path(), "Ontology(\nAnnotationAssertion(<c> <x> \"a \\\"\nClassAssertion(<A> <i>)\n)\n\")\nClassAssertion(<A> <j>)\n)\n").unwrap();
        let out = try_build(source.path()).unwrap().unwrap();
        let text = fs::read_to_string(out.path()).unwrap();
        assert!(text.contains("\nClassAssertion(<A> <i>)\n"), "{text}");
        assert!(text.contains(&format!("\nClassAssertion(<A> {MERGED})\n")), "{text}");
        fs::write(source.path(), "Ontology(\nAnnotationAssertion(<c> <x> \"a\n\") ClassAssertion(<A> <i>)\nClassAssertion(<A> <j>)\n)\n").unwrap();
        assert!(try_build(source.path()).unwrap().is_none());
    }

    #[test]
    fn contradictory_identity_source_declines() {
        let _test_env = crate::test_env::write();
        let source = TempPath::new(".source.ofn");
        fs::write(
            source.path(),
            "Ontology(\nClassAssertion(<A> <a>)\n\
             SameIndividual(<a> <b>)\nDifferentIndividuals(<a> <b>)\n)\n",
        )
        .unwrap();
        assert!(try_build(source.path()).unwrap().is_none());
    }

    /// Re-validation of this rewrite is skipped for the orchestrator's own
    /// output (`TrustedRewrite`). The rewrite copies every non-ABox line
    /// verbatim, keeps each class expression of a `ClassAssertion` verbatim,
    /// keeps the named role of an `ObjectPropertyAssertion`, drops identity
    /// axioms, and replaces individuals by the one fresh named individual
    /// `<urn:km:positive-abox-quotient>`. This test fails if the rewrite of a
    /// valid source is ever rejected by `check_source`.
    #[test]
    fn quotients_of_valid_sources_pass_conformance() {
        let _test_env = crate::test_env::write();
        // The rewrite admits only full-IRI roles and full-IRI or blank-node
        // individuals.
        let sources = [
            "Prefix(:=<http://e/>)\nOntology(<http://e/o>\n\
             Declaration(Class(:A))\nDeclaration(ObjectProperty(:r))\nDeclaration(NamedIndividual(<http://e/a>))\n\
             SubClassOf(:A ObjectSomeValuesFrom(:r :B))\n\
             ClassAssertion(:A <http://e/a>)\nClassAssertion(ObjectSomeValuesFrom(:r ObjectIntersectionOf(:A :B)) <http://e/b>)\n\
             ObjectPropertyAssertion(<http://e/r> <http://e/a> <http://e/b>)\nObjectPropertyAssertion(<http://e/r> <http://e/b> _:c)\n\
             SameIndividual(<http://e/a> <http://e/d>)\nDifferentIndividuals(<http://e/a> <http://e/b>)\n)\n",
            "Prefix(:=<http://e/>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(\n\
             AnnotationAssertion(rdfs:label :A \"A\")\n\
             ClassAssertion(Annotation(rdfs:comment \"c\") :A <http://e/a>)\n\
             ClassAssertion(:A _:x)\nObjectPropertyAssertion(<http://e/r> _:x <http://e/a>)\n)\n",
        ];
        for text in sources {
            crate::frontend::conformance::check_source(text)
                .unwrap_or_else(|e| panic!("fixture must be valid: {e}\n{text}"));
            let source = TempPath::new(".source.ofn");
            fs::write(source.path(), text).unwrap();
            let quotient = try_build(source.path()).unwrap().expect("quotient");
            let rewritten = fs::read_to_string(quotient.path()).unwrap();
            crate::frontend::conformance::check_source(&rewritten)
                .unwrap_or_else(|e| panic!("quotient rejected: {e}\n{rewritten}"));
        }
    }
}
