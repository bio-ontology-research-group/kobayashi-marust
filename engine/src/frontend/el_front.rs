//! The OWL source handed to the clausifier, for the per-run EL frontend check.
//!
//! Under `KM_ELFRONT_SRC=PATH` (set by `km classify --el-front-checker`) the
//! frontend writes, as JSON to `PATH`, the ontology exactly as `normalise`
//! receives it (after parsing and the source-level rewrites that precede
//! clausification), the domain records of the RBox pass, and the definer map
//! of the clausifier (`Q_i ≡ C`). The EL worker reads it back
//! (`crate::elfront`) and hands it, with its own clause rows, to the Lean
//! checker `el-front-check` (`lean/ContextCalculus/ELFrontCheck.lean`,
//! docs/EL-RUST-REFINEMENT.md section 17). The record is data only: nothing in
//! the clausifier reads it. The axioms are trusted to be the parsed source;
//! the definer map is an untrusted hint the checker verifies.

use super::rbox::RboxRecord;
use super::syntax::{Axiom, Concept, Ontology};
use serde::{Deserialize, Serialize};

pub const ENV: &str = "KM_ELFRONT_SRC";

pub fn enabled() -> bool {
    std::env::var_os(ENV).is_some()
}

/// One source axiom in the checked fragment.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum SrcAxiom {
    Sub(Concept, Concept),
    Equiv(Concept, Concept),
    Disj(Concept, Concept),
    Dom(String, Concept),
    RSub(String, String),
    Chain(String, String, String),
    Trans(String),
    Refl(String),
    Sym(String),
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct ElFrontSource {
    pub axioms: Vec<SrcAxiom>,
    /// `(definer, concept)` of the clausifier.
    pub definers: Vec<(String, Concept)>,
    /// Source parts outside the checked fragment (the check then refuses).
    pub unsupported: Vec<String>,
}

/// The source axioms of `ontology` (TBox, RBox; the ABox and rules are
/// outside the checked fragment).
pub fn source(ontology: &Ontology, definers: &[(String, Concept)]) -> ElFrontSource {
    let mut out = ElFrontSource::default();
    for (head, count) in ontology.dropped_source_axioms() {
        if *count > 0 {
            out.unsupported.push(format!("dropped {head} x{count}"));
        }
    }
    for ax in ontology.axioms_iter() {
        let a = match ax {
            Axiom::SubClassOf(c, d) => SrcAxiom::Sub(c.clone(), d.clone()),
            Axiom::EquivalentClasses(c, d) => SrcAxiom::Equiv(c.clone(), d.clone()),
            Axiom::DisjointClasses(c, d) => SrcAxiom::Disj(c.clone(), d.clone()),
            Axiom::RoleInclusion(r, s) => SrcAxiom::RSub(r.clone(), s.clone()),
            Axiom::RoleChain(rs, s) if rs.len() == 2 => {
                SrcAxiom::Chain(rs[0].clone(), rs[1].clone(), s.clone())
            }
            Axiom::RoleChain(rs, s) if rs.len() == 1 => SrcAxiom::RSub(rs[0].clone(), s.clone()),
            Axiom::TransitiveRole(r) => SrcAxiom::Trans(r.clone()),
            Axiom::ReflexiveRole(r) => SrcAxiom::Refl(r.clone()),
            Axiom::SymmetricRole(r) => SrcAxiom::Sym(r.clone()),
            other => {
                let name = format!("{other:?}");
                let head = name.split(['(', ' ']).next().unwrap_or("axiom").to_string();
                if !out.unsupported.contains(&head) {
                    out.unsupported.push(head);
                }
                continue;
            }
        };
        out.axioms.push(a);
    }
    let mut defs: Vec<(String, Concept)> = definers.to_vec();
    defs.sort_by(|a, b| a.0.cmp(&b.0));
    out.definers = defs;
    out
}

/// Add the RBox pass's domain records (`ObjectPropertyDomain` with a named
/// class stays on that path) and write the record.
pub fn finish(mut src: ElFrontSource, rbox: &[RboxRecord]) {
    for r in rbox {
        match r {
            RboxRecord::Domain(p, d) => src.axioms.push(SrcAxiom::Dom(
                p.clone(),
                if d == "owl:Thing" { Concept::Top } else { Concept::Name(d.clone()) },
            )),
            RboxRecord::Range(..) => {
                if !src.unsupported.iter().any(|u| u == "range") {
                    src.unsupported.push("range".into());
                }
            }
            RboxRecord::Inverse(..) => {
                if !src.unsupported.iter().any(|u| u == "inverse") {
                    src.unsupported.push("inverse".into());
                }
            }
            _ => {}
        }
    }
    let Some(path) = std::env::var_os(ENV) else { return };
    let written = std::fs::File::create(&path).map_err(|e| e.to_string()).and_then(|f| {
        serde_json::to_writer(std::io::BufWriter::new(f), &src).map_err(|e| e.to_string())
    });
    if let Err(error) = written {
        eprintln!("KM_ELFRONT: cannot write the source record: {error}");
    }
}

/// Read the record back (the worker).
pub fn load() -> Result<ElFrontSource, String> {
    let path = std::env::var_os(ENV).ok_or("no KM_ELFRONT_SRC")?;
    let bytes = std::fs::read(&path).map_err(|e| format!("cannot read the source record: {e}"))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("bad source record: {e}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::syntax::Role;

    #[test]
    fn source_keeps_el_axioms_and_flags_the_rest() {
        let mut o = Ontology::new();
        let a = Concept::Name("A".into());
        let ex = Concept::Exists(Role::Name("r".into()), Box::new(Concept::Name("B".into())));
        o.add(Axiom::SubClassOf(a.clone(), ex.clone()));
        o.add(Axiom::RoleInclusion("r".into(), "s".into()));
        o.add(Axiom::RoleChain(vec!["r".into(), "s".into()], "s".into()));
        o.add(Axiom::TransitiveRole("s".into()));
        o.add(Axiom::ConceptAssertion(a.clone(), "i".into()));
        let src = source(&o, &[("Q_0".into(), ex.clone())]);
        assert_eq!(
            src.axioms,
            vec![
                SrcAxiom::Sub(a, ex.clone()),
                SrcAxiom::RSub("r".into(), "s".into()),
                SrcAxiom::Chain("r".into(), "s".into(), "s".into()),
                SrcAxiom::Trans("s".into()),
            ]
        );
        assert_eq!(src.definers, vec![("Q_0".to_string(), ex)]);
        // an ABox is outside the checked fragment: the check refuses
        assert_eq!(src.unsupported, vec!["ConceptAssertion".to_string()]);
    }
}
