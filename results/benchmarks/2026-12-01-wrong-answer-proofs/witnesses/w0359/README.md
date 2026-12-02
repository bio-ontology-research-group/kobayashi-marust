# w0359: O consistent (ore input `ore_ont_3411`)

Witness for the wrong answers of Whelk (classification, wrong "inconsistent", 1 differing), Whelk (consistency, wrong "inconsistent", 1 differing).

Status: **verified**. HermiT, Openllet, Konclude 0.7.0 confirm; KM agrees; Lean: reduce-whelk/ext.ofn: accepted; ext.ofn: cannot_check.

Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency (`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.
KM model export checked by the Lean finite-model checker: reduce-whelk/ext.ofn: accepted; ext.ofn: cannot_check.
- smallest failing module for Whelk: status ok, 7 axioms (`reduce-whelk/S.ofn`): Whelk still makes the wrong claim on S, while S+Q is consistent for HermiT, Openllet, Konclude 0.7.0, KM 1.9.0; Lean finite model accepted
