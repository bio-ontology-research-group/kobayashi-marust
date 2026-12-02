# w0034: O consistent (ore input `ore_ont_11016`)

Witness for the wrong answers of JFact (classification, wrong "inconsistent", 1 differing), OxidOWL (classification, wrong "inconsistent", 1 differing), JFact (consistency, wrong "inconsistent", 1 differing), OxidOWL (consistency, wrong "inconsistent", 1 differing).
One proof serves all of them: they all get this entailment wrong.

Status: **verified**. HermiT, Openllet, Konclude 0.7.0 confirm; KM agrees; Lean: reduce-jfact/ext.ofn: cannot_check; reduce-oxidowl/ext.ofn: accepted; ext.ofn: cannot_check.

Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency (`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.
KM model export checked by the Lean finite-model checker: reduce-jfact/ext.ofn: cannot_check; reduce-oxidowl/ext.ofn: accepted; ext.ofn: cannot_check.
- smallest failing module for JFact: status ok, 6 axioms (`reduce-jfact/S.ofn`): JFact still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model cannot_check
- smallest failing module for OxidOWL: status ok, 2 axioms (`reduce-oxidowl/S.ofn`): OxidOWL still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model accepted
