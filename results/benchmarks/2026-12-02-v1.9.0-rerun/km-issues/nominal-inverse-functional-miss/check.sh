#!/bin/sh
# KM wrong answer found by the 1.9.0 rerun of the justification suite (fuzz-standard-fz4-m32_246, query 002):
# HermiT finds a removable axiom in 3 of KM's justifications because KM misses the entailment on the subset.
# Minimal test (5 logical axioms): r functional and inverse functional, A ⊑ ∃r.{a}, C ⊑ ∃r⁻.A ⊓ ∃r⁻.D, r(a, a).
# An x in C has r-predecessors y in A and z in D; r(y, a) and functionality give x = a; r(a, a) and inverse
# functionality give y = z = a; so C ⊑ A and C ⊑ D. KM 1.6.5, 1.7.0, 1.8.0, the release merge and 1.9.0 answer
# neither (route ht_bridge, with and without its saturation pre-pass).
# Fixed in release/v1.9.0 2416fcf3 (docs/KONCLUDE-HT-ALGORITHM-PROOF.md, section 7): PASS from there on.
# Usage: check.sh /path/to/km   -> PASS or FAIL
km=${1:-km}
here=$(dirname "$0")
out=$(KM_THREADS=1 "$km" classify --lines "$here/test.ofn")
if echo "$out" | grep -q "$(printf 'SUB\t:C\t:A')" && echo "$out" | grep -q "$(printf 'SUB\t:C\t:D')"; then echo PASS; else echo FAIL; fi
