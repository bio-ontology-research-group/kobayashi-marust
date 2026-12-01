#!/bin/sh
# KM wrong answer found by the random-ontology suite (scaled-alchi-250-1): KM misses C20 SubClassOf C137.
# Entailed (HermiT, FaCT++, Konclude agree): C20 sub C1 sub r3 some C153, r3 sub r7 sub r8, r8 transitive,
# C153 sub C59 sub C185 sub C137 sub r8 some C245, so C20 sub r8 some C245, and C137 = C20 and r8 some C245.
# Usage: check.sh /path/to/km   -> prints PASS or FAIL (KM head ccb8e659 and 1.7.0: FAIL, 20 of 20 runs).
km=${1:-km}
here=$(dirname "$0")
if KM_THREADS=1 "$km" classify --lines "$here/test.ofn" | grep -q "$(printf 'SUB\t:C20\t:C137')"; then echo PASS; else echo FAIL; fi
