# w0531: 120RollFilm ⋢ LargeFormatFilm (ore input `ore_ont_6967`)

Witness for the wrong answers of JFact (classification, unsound subsumption, 47 differing).

Status: **verified**. HermiT, Openllet, Konclude 0.7.0 confirm; KM agrees; Lean: reduce-jfact/ext.ofn: cannot_check; ext.ofn: cannot_check.

Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency (`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.
KM model export checked by the Lean finite-model checker: reduce-jfact/ext.ofn: cannot_check; ext.ofn: cannot_check.
- smallest failing module for JFact: status ok, 7 axioms (`reduce-jfact/S.ofn`): JFact still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model cannot_check
