//! Entity names in `km classify` output (`--iris source|full`,
//! docs/INPUT-FORMATS.md, "Entity names in output").
//!
//! Internally, KM's parser (`frontend::iri::IriRegistry`) resolves every entity
//! token once into its exact absolute IRI, and every internal stage works on
//! absolute IRIs. Therefore `--iris full` needs no post-hoc name translation.
//!
//! By default (`--iris source`), [`SourceAbbrev`] applies the exact inverse of
//! the parser's resolution table at the output boundary:
//! - an entity spelled with one unique unambiguous abbreviated name (`ex:A`,
//!   `:a`) is printed with that source spelling;
//! - an entity written as a full IRI `<...>`, written in more than one
//!   spelling, or whose abbreviated text would collide with another entity's
//!   printed full IRI (such as `<tag:P>` or `<urn:x_B>`) is printed as its
//!   exact absolute IRI;
//! - inputs in non-Functional syntaxes (OWL/XML, RDF/XML, Turtle) and full-IRI
//!   Functional-Syntax documents (such as OBO) use [`SourceAbbrev::identity`],
//!   doing zero work at output time.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;

use crate::frontend::iri;
use crate::fxhash::{FxHashMap, FxHashSet};

use super::OrchestrateError;

/// The `--iris` option.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IriMode {
    /// Names as the source spells them (the default).
    Source,
    /// Every name as its full IRI.
    Full,
}

impl IriMode {
    pub fn parse(value: &str) -> Result<Self, String> {
        match value {
            "source" => Ok(IriMode::Source),
            "full" => Ok(IriMode::Full),
            other => Err(format!("--iris takes source or full, got {other:?}")),
        }
    }

    /// `KM_IRIS`, for clients that cannot pass flags; `source` when unset.
    pub fn from_env() -> Result<Self, String> {
        match std::env::var("KM_IRIS") {
            Ok(value) if !value.is_empty() => IriMode::parse(&value),
            _ => Ok(IriMode::Source),
        }
    }
}

/// Strictly injective inverse of the parser's IRI resolution table, mapping
/// resolved absolute IRIs back to their unambiguous `--iris source` spellings.
///
/// Built from the exact validated, post-lenient Functional-Syntax document that
/// KM classifies. Empty (`is_identity() == true`) whenever no non-builtin user
/// entity has an abbreviated source spelling (including all non-Functional
/// syntaxes and all full-IRI OBO ontologies).
#[derive(Clone, Debug, Default)]
pub struct SourceAbbrev {
    /// Absolute IRI -> unambiguous abbreviated source spelling (only entries
    /// where `source_spelling != abs_iri`).
    abs_to_source: HashMap<String, String>,
}

impl SourceAbbrev {
    /// Identity mapper (zero work at output): used for `--iris full`,
    /// non-Functional syntaxes (OWL/XML, RDF/XML, Turtle), and full-IRI
    /// Functional-Syntax inputs.
    pub fn identity() -> Self {
        SourceAbbrev {
            abs_to_source: HashMap::new(),
        }
    }

    pub fn is_identity(&self) -> bool {
        self.abs_to_source.is_empty()
    }

    /// Build a [`SourceAbbrev`] from an ontology path (applying lenient source
    /// rewriting first when lenient mode is enabled). Non-Functional syntaxes
    /// (OWL/XML, RDF/XML, Turtle) always return [`SourceAbbrev::identity`].
    pub fn for_input(path: &Path) -> Result<Self, OrchestrateError> {
        if super::input::sniff(path)? != super::input::InputFormat::Functional {
            return Ok(Self::identity());
        }
        let _synth = crate::frontend::synthetic::enter_fresh();
        let raw = std::fs::read_to_string(path)?;
        let source = if crate::frontend::lenient::enabled() {
            let (rewritten, _) = crate::frontend::lenient::rewrite_source(&raw)
                .map_err(OrchestrateError::from_conformance)?;
            rewritten
        } else {
            Cow::Borrowed(raw.as_str())
        };
        Self::from_functional_source(&source)
    }

    /// Exact inverse map (`printed_source_name -> exact_abs_iri`) for every
    /// entity abbreviated by this table. Because `SourceAbbrev` is strictly
    /// injective, any printed name not present as a key is already its own
    /// exact absolute IRI.
    pub fn source_to_abs_map(&self) -> HashMap<String, String> {
        self.abs_to_source
            .iter()
            .map(|(abs, src)| (src.clone(), abs.clone()))
            .collect()
    }

    /// Build the exact inverse source-spelling map from a Functional-Syntax
    /// document using the parser's prefix resolver and streaming logical-token
    /// walker (`frontend::iri::for_each_logical_token`).
    pub fn from_functional_source(text: &str) -> Result<Self, OrchestrateError> {
        let prefixes = iri::parse_prefixes(text).map_err(OrchestrateError::InvalidOntology)?;
        let bases: Vec<&str> = prefixes.values().map(String::as_str).collect();

        #[derive(Clone)]
        enum Spelling {
            Single(String),
            Multiple,
        }

        let mut full_seen: FxHashSet<&str> = FxHashSet::default();
        let mut spellings: FxHashMap<String, Spelling> = FxHashMap::default();
        let mut abbrev_seen: FxHashSet<&str> = FxHashSet::default();

        let mut skip_datatype_after_caret = false;
        let walk = iri::for_each_logical_token(text, |token| {
            // Skip literals, language tags, typed-literal datatype suffixes
            // (`^^` followed by datatype token), and blank nodes: only named
            // classes, properties, and individuals appear in reasoning output.
            if token == "^^" || token == "^" {
                skip_datatype_after_caret = true;
                return;
            }
            if skip_datatype_after_caret {
                skip_datatype_after_caret = false;
                return;
            }
            if token.is_empty()
                || token == "="
                || token.starts_with(['"', '@'])
                || token.starts_with("_:")
                || token.starts_with("^^")
            {
                return;
            }
            if let Some(inner) = token.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
                let scheme_collides = !inner.starts_with("http://")
                    && !inner.starts_with("https://")
                    && inner
                        .split_once(':')
                        .is_some_and(|(p, l)| !l.starts_with("//") && prefixes.contains_key(p));
                if scheme_collides || bases.iter().any(|b| inner.starts_with(b)) {
                    full_seen.insert(inner);
                }
                return;
            }
            if !abbrev_seen.insert(token) {
                return;
            }
            let Some((prefix, local)) = token.split_once(':') else {
                return;
            };
            if local.starts_with('=') || local.starts_with("//") {
                return;
            }
            let Some(base) = prefixes.get(prefix) else {
                return;
            };
            let abs_iri = format!("{base}{local}");
            if iri::builtin_by_iri(&abs_iri).is_some()
                || abs_iri == iri::RDFS_LITERAL_IRI
                || abs_iri == iri::OWL_REAL_IRI
                || crate::frontend::conformance::datatypes::builtin(&abs_iri)
            {
                return;
            }
            spellings
                .entry(abs_iri)
                .and_modify(|existing| match existing {
                    Spelling::Single(prev) if prev == token => {}
                    _ => *existing = Spelling::Multiple,
                })
                .or_insert_with(|| Spelling::Single(token.to_owned()));
        });

        if walk.is_err() || spellings.is_empty() {
            return Ok(Self::identity());
        }

        let mut preferred: HashMap<String, String> = HashMap::new();
        let mut claimed_full: HashSet<String> = full_seen
            .iter()
            .map(|s| crate::frontend::lenient::unescape_iri(s).into_owned())
            .collect();

        for (abs_iri, spelling) in spellings {
            let unescaped_abs = crate::frontend::lenient::unescape_iri(&abs_iri).into_owned();
            if full_seen.contains(abs_iri.as_str()) {
                claimed_full.insert(unescaped_abs);
                continue;
            }
            match spelling {
                Spelling::Single(src) if src != unescaped_abs => {
                    preferred.insert(unescaped_abs, src);
                }
                _ => {
                    claimed_full.insert(unescaped_abs);
                }
            }
        }

        // Collision fixpoint: if any entity's abbreviated spelling equals
        // another entity's printed full IRI, switch the colliding abbreviated
        // entity to its own absolute IRI until no collision remains.
        loop {
            let collided: Vec<String> = preferred
                .iter()
                .filter(|(_, src_name)| claimed_full.contains(src_name.as_str()))
                .map(|(abs, _)| abs.clone())
                .collect();
            if collided.is_empty() {
                break;
            }
            for abs in collided {
                preferred.remove(&abs);
                claimed_full.insert(abs);
            }
        }

        Ok(SourceAbbrev {
            abs_to_source: preferred,
        })
    }

    /// Map one resolved absolute IRI (or `ObjectInverseOf(<abs>)`) to its
    /// `--iris source` printed name.
    pub fn name<'a>(&'a self, abs_iri: &'a str) -> Cow<'a, str> {
        if self.abs_to_source.is_empty() {
            return Cow::Borrowed(abs_iri);
        }
        if let Some(source_name) = self.abs_to_source.get(abs_iri) {
            return Cow::Borrowed(source_name.as_str());
        }
        if let Some(inner) = abs_iri
            .strip_prefix("ObjectInverseOf(")
            .and_then(|rest| rest.strip_suffix(')'))
        {
            let mapped = self.name(inner);
            if mapped.as_ref() != inner {
                return Cow::Owned(format!("ObjectInverseOf({mapped})"));
            }
        }
        Cow::Borrowed(abs_iri)
    }

    fn list(&self, names: &mut Vec<String>) {
        if self.is_identity() {
            return;
        }
        for name in names.iter_mut() {
            if let Some(mapped) = self.abs_to_source.get(name.as_str()) {
                *name = mapped.clone();
            } else if name.starts_with("ObjectInverseOf(") {
                *name = self.name(name).into_owned();
            }
        }
        names.sort();
        names.dedup();
    }

    fn pairs(&self, pairs: &mut Vec<[String; 2]>, unordered: bool) {
        if self.is_identity() {
            return;
        }
        for pair in pairs.iter_mut() {
            for name in pair.iter_mut() {
                if let Some(mapped) = self.abs_to_source.get(name.as_str()) {
                    *name = mapped.clone();
                } else if name.starts_with("ObjectInverseOf(") {
                    *name = self.name(name).into_owned();
                }
            }
            if unordered && pair[0] > pair[1] {
                pair.swap(0, 1);
            }
        }
        pairs.sort();
        pairs.dedup();
    }

    fn triples(&self, rows: &mut Vec<[String; 3]>) {
        if self.is_identity() {
            return;
        }
        for row in rows.iter_mut() {
            for name in row.iter_mut() {
                if let Some(mapped) = self.abs_to_source.get(name.as_str()) {
                    *name = mapped.clone();
                } else if name.starts_with("ObjectInverseOf(") {
                    *name = self.name(name).into_owned();
                }
            }
        }
        rows.sort();
        rows.dedup();
    }

    /// Apply `--iris source` abbreviation to a plain classification result.
    pub fn classification(&self, c: &mut super::Classification) {
        if self.is_identity() {
            return;
        }
        self.pairs(&mut c.subsumptions, false);
        self.list(&mut c.unsatisfiable);
    }

    /// Apply `--iris source` abbreviation to a JSON classification result,
    /// renumbering grouped taxonomy IDs to match sorted source spellings.
    pub fn json(&self, j: &mut super::JsonClassification) {
        if self.is_identity() {
            return;
        }
        self.classification(&mut j.classification);
        let Some(grouped) = j.grouped_subsumptions.as_mut() else {
            return;
        };
        let names: Vec<String> = grouped
            .iris
            .iter()
            .map(|iri| self.name(iri).into_owned())
            .collect();
        let mut order: Vec<usize> = (0..names.len()).collect();
        order.sort_by(|&a, &b| names[a].cmp(&names[b]));
        let mut new_id = vec![0u32; names.len()];
        for (position, &old) in order.iter().enumerate() {
            new_id[old] = position as u32;
        }
        let remap = |ids: &[u32]| -> Vec<u32> {
            let mut out: Vec<u32> = ids.iter().map(|&id| new_id[id as usize]).collect();
            out.sort_unstable();
            out.dedup();
            out
        };
        grouped.rows = std::mem::take(&mut grouped.rows)
            .into_iter()
            .map(|(subject, supers)| (new_id[subject as usize], remap(&supers)))
            .collect();
        if let Some(graph) = grouped.reachability_graph.as_mut() {
            let mut renumbered = vec![Vec::new(); graph.len()];
            for (old, successors) in graph.iter().enumerate() {
                renumbered[new_id[old] as usize] = remap(successors);
            }
            *graph = renumbered;
        }
        grouped.iris = order
            .iter()
            .map(|&old| Arc::from(names[old].as_str()))
            .collect();
    }

    /// Apply `--iris source` abbreviation to every row of `--realize`,
    /// `--values`, `--different`, `--properties`, `--data-properties`, and `--top`.
    pub fn extended(&self, e: &mut super::realize::Extended) {
        if self.is_identity() {
            return;
        }
        self.classification(&mut e.realization.classification);
        self.pairs(&mut e.realization.types, false);
        self.pairs(&mut e.realization.same, true);
        if let Some(p) = e.properties.as_mut() {
            self.pairs(&mut p.sub, false);
            self.list(&mut p.top);
            self.list(&mut p.bottom);
            self.pairs(&mut p.domains, false);
            self.pairs(&mut p.ranges, false);
        }
        if let Some(d) = e.data_properties.as_mut() {
            self.pairs(&mut d.sub, false);
            self.list(&mut d.top);
            self.list(&mut d.bottom);
            self.pairs(&mut d.domains, false);
            self.pairs(&mut d.disjoint, false);
        }
        if let Some(values) = e.abox.values.as_mut() {
            self.triples(values);
        }
        if let Some(different) = e.abox.different.as_mut() {
            self.pairs(different, true);
        }
        if let Some(top) = e.top.as_mut() {
            self.list(top);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_iri_obo_document_uses_identity_fast_path() {
        let _test_env = crate::test_env::read();
        let doc = "\
Prefix(:=<http://km-benchmark.example/obo-bfo#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://km-benchmark.example/obo-bfo>
  Declaration(Class(<http://purl.obolibrary.org/obo/BFO_0000001>))
  Declaration(DataProperty(<http://purl.obolibrary.org/obo/dp>))
  DataPropertyRange(<http://purl.obolibrary.org/obo/dp> xsd:string)
  SubClassOf(<http://purl.obolibrary.org/obo/BFO_0000001> owl:Thing)
)";
        let abbrev = SourceAbbrev::from_functional_source(doc).unwrap();
        assert!(abbrev.is_identity());
    }

    #[test]
    fn unique_prefixed_spellings_abbreviate_and_mixed_spellings_stay_full() {
        let _test_env = crate::test_env::read();
        let doc = "\
Prefix(p:=<http://x/o#>)
Prefix(q:=<http://x/o#>)
Ontology(<http://x/o>
  Declaration(Class(p:A))
  Declaration(Class(p:C))
  Declaration(Class(q:D))
  SubClassOf(p:A p:C)
  SubClassOf(q:C q:D)
)";
        let abbrev = SourceAbbrev::from_functional_source(doc).unwrap();
        assert_eq!(abbrev.name("http://x/o#A"), "p:A");
        assert_eq!(abbrev.name("http://x/o#C"), "http://x/o#C");
        assert_eq!(abbrev.name("http://x/o#D"), "q:D");
    }

    #[test]
    fn collision_with_verbatim_full_iri_and_lenient_declaration_stays_injective() {
        let _test_env = crate::test_env::read();
        // A24-1a: AnnotationProperty(<tag:P>) does not block abbreviating Class(tag:P).
        let ap_doc = "\
Prefix(tag:=<http://ex.org/w01#>)
Ontology(<http://ex.org/w01>
  Declaration(Class(tag:P))
  Declaration(AnnotationProperty(<tag:P>))
  SubClassOf(tag:P owl:Nothing)
)";
        let ap_abbrev = SourceAbbrev::from_functional_source(ap_doc).unwrap();
        assert_eq!(ap_abbrev.name("http://ex.org/w01#P"), "tag:P");

        // Coexisting logical <tag:P> and tag:P must stay disjoint.
        let both_doc = "\
Prefix(tag:=<http://ex.org/w01#>)
Ontology(<http://ex.org/w01>
  Declaration(Class(<tag:P>))
  Declaration(Class(tag:P))
)";
        let both_abbrev = SourceAbbrev::from_functional_source(both_doc).unwrap();
        assert_eq!(both_abbrev.name("tag:P"), "tag:P");
        assert_eq!(both_abbrev.name("http://ex.org/w01#P"), "http://ex.org/w01#P");

        // A24-1f: a:B (urn:x_B) + lenient-injected <urn:x_B> + urn:x_B (http://evil.org/x_B).
        let urn_doc = "\
Prefix(a:=<urn:x_>)
Prefix(urn:=<http://evil.org/>)
Ontology(<http://ex.org/w06>
  Declaration(Class(urn:x_B))
  Declaration(Class(<urn:x_B>))
  SubClassOf(a:B owl:Nothing)
)";
        let urn_abbrev = SourceAbbrev::from_functional_source(urn_doc).unwrap();
        assert_eq!(urn_abbrev.name("urn:x_B"), "urn:x_B");
        assert_eq!(urn_abbrev.name("http://evil.org/x_B"), "http://evil.org/x_B");
    }

    #[test]
    fn unordered_pairs_reorder_after_source_abbreviation() {
        let _test_env = crate::test_env::read();
        let doc = "\
Prefix(z:=<http://a.org/>)
Prefix(a:=<http://z.org/>)
Ontology(<http://ex.org/o>
  Declaration(NamedIndividual(z:y))
  Declaration(NamedIndividual(a:x))
)";
        let abbrev = SourceAbbrev::from_functional_source(doc).unwrap();
        let mut same = vec![["http://a.org/y".to_string(), "http://z.org/x".to_string()]];
        abbrev.pairs(&mut same, true);
        assert_eq!(same, vec![["a:x".to_string(), "z:y".to_string()]]);
    }

    #[test]
    fn object_inverse_of_abbreviates_when_inner_abbreviates_and_keeps_full_on_collision() {
        let _test_env = crate::test_env::read();
        let doc = "\
Prefix(:=<http://ex.org/d01#>)
Prefix(tag:=<http://ex.org/d01#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/d01>
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(<tag:p>))
  Declaration(ObjectProperty(tag:p))
  InverseObjectProperties(:r :s)
)";
        let abbrev = SourceAbbrev::from_functional_source(doc).unwrap();
        assert_eq!(abbrev.name("http://ex.org/d01#r"), ":r");
        assert_eq!(
            abbrev.name("ObjectInverseOf(http://ex.org/d01#s)"),
            "ObjectInverseOf(:s)"
        );
        assert_eq!(
            abbrev.name("ObjectInverseOf(http://ex.org/d01#p)"),
            "ObjectInverseOf(http://ex.org/d01#p)"
        );
        assert_eq!(
            abbrev.name("ObjectInverseOf(tag:p)"),
            "ObjectInverseOf(tag:p)"
        );
        let mut subprops = vec![
            [
                "http://ex.org/d01#r".to_string(),
                "ObjectInverseOf(http://ex.org/d01#s)".to_string(),
            ],
            [
                "http://ex.org/d01#s".to_string(),
                "ObjectInverseOf(http://ex.org/d01#r)".to_string(),
            ],
        ];
        abbrev.pairs(&mut subprops, false);
        assert_eq!(
            subprops,
            vec![
                [":r".to_string(), "ObjectInverseOf(:s)".to_string()],
                [":s".to_string(), "ObjectInverseOf(:r)".to_string()],
            ]
        );
    }
}
