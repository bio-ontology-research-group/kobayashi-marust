# w0388: O consistent (ore input `ore_ont_3917`)

Witness for the wrong answers of JFact (classification, wrong "inconsistent", 1 differing), JFact (consistency, wrong "inconsistent", 1 differing).

Status: **verified**. HermiT, Openllet, Konclude 0.7.0 confirm; KM agrees; Lean: reduce-jfact/ext.ofn: cannot_check; ext.ofn: cannot_check.

Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency (`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.
KM model export checked by the Lean finite-model checker: reduce-jfact/ext.ofn: cannot_check; ext.ofn: cannot_check.
- smallest failing module for JFact: status result-not-reproduced
