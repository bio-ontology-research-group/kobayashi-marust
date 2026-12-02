# w0062: O consistent (ore input `ore_ont_11647`)

Witness for the wrong answers of OxidOWL (classification, wrong "inconsistent", 1 differing), OxidOWL (consistency, wrong "inconsistent", 1 differing).

Status: **verified**. HermiT, Openllet, Konclude 0.7.0 confirm; KM agrees; Lean: reduce-oxidowl/ext.ofn: cannot_check; ext.ofn: cannot_check.

Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency (`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.
KM model export checked by the Lean finite-model checker: reduce-oxidowl/ext.ofn: cannot_check; ext.ofn: cannot_check.
- smallest failing module for OxidOWL: status ok, 1 axioms (`reduce-oxidowl/S.ofn`): OxidOWL still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model cannot_check
