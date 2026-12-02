# w0269: Sigma28-80_3.5-5.6MACRO satisfiable (ore input `ore_ont_16708`)

Witness for the wrong answers of JFact (classification, unsound unsatisfiable class, 42 differing).

Status: **verified**. HermiT, Openllet, Konclude 0.7.0 confirm; KM agrees; Lean: reduce-jfact/ext.ofn: cannot_check; ext.ofn: cannot_check.

Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency (`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.
KM model export checked by the Lean finite-model checker: reduce-jfact/ext.ofn: cannot_check; ext.ofn: cannot_check.
- smallest failing module for JFact: status ok, 4 axioms (`reduce-jfact/S.ofn`): JFact still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model cannot_check
