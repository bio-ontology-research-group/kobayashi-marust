# w0023: O consistent (ore input `ore_ont_10702`)

Witness for the wrong answers of OxidOWL (classification, wrong "inconsistent", 1 differing), Whelk (classification, wrong "inconsistent", 1 differing), OxidOWL (consistency, wrong "inconsistent", 1 differing), Whelk (consistency, wrong "inconsistent", 1 differing).
One proof serves all of them: they all get this entailment wrong.

Status: **verified**. HermiT, Openllet, Konclude 0.7.0 confirm; KM agrees; Lean: reduce-oxidowl/ext.ofn: accepted; reduce-whelk/ext.ofn: accepted; ext.ofn: cannot_check.

Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency (`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.
KM model export checked by the Lean finite-model checker: reduce-oxidowl/ext.ofn: accepted; reduce-whelk/ext.ofn: accepted; ext.ofn: cannot_check.
- smallest failing module for OxidOWL: status ok, 3 axioms (`reduce-oxidowl/S.ofn`): OxidOWL still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model accepted
- smallest failing module for Whelk: status ok, 3 axioms (`reduce-whelk/S.ofn`): Whelk still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model accepted
