"""Normalise km --lines output: drop SUB lines whose subclass is UNSAT."""
import sys
L=[l.rstrip("\n") for l in sys.stdin]
uns={l.split("\t")[1] for l in L if l.startswith("UNSAT")}
for l in sorted(L):
    if l.startswith("SUB") and l.split("\t")[1] in uns: continue
    print(l)
