#!/bin/sh
# KM wrong answer found by the justification suite (fuzz-standard-fz4-m37_126, query D SubClassOf F):
# `km explain` returns a justification with all 10 logical axioms, but the 9 without
# SubClassOf(ObjectIntersectionOf(B D) F) already entail D SubClassOf F (HermiT, and km classify itself),
# and km explain returns those 9 (plus Declaration(Class(F))) as a second justification. Both carry
# subsetMinimal / oracleSubsetMinimal true. The same happens through the Protégé plugin.
# Usage: check.sh /path/to/km   -> PASS when no returned justification strictly contains the logical axioms
# of another one (KM head ccb8e659 and 1.7.0: FAIL).
km=${1:-km}
here=$(dirname "$0")
KM_THREADS=1 "$km" explain --max-justifications 10 "$here/test.ofn" subclass http://ex.org/D http://ex.org/F | python3 -c '
import json, sys
d = json.load(sys.stdin)
sets = [frozenset(a["functionalSyntax"] for a in j["axioms"] if not a["functionalSyntax"].startswith("Declaration(")) for j in d["justifications"]]
bad = [(len(a), len(b)) for a in sets for b in sets if b < a]
print("FAIL", bad) if bad else print("PASS")'
