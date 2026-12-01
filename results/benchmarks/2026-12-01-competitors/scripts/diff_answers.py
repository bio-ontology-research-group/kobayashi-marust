"""Show how classification answers differ on one input (untimed, for the agreement analysis).

  diff_answers.py <root> <ontology> <reasoner> [<reasoner> ...] [--examples 15]

Reads each reasoner's strict-adapter output (out/<r>/<o>/cls/canon.normalized.json),
closes the subsumptions transitively, drops unsatisfiable classes, and prints for
the first reasoner against each other one: consistency, unsatisfiable classes only
in one of them, and subsumptions A <= B (named classes) only in one of them.
"""
import gzip
import json
import sys
from pathlib import Path

OWL = 'http://www.w3.org/2002/07/owl#'
TOP, BOTTOM = OWL + 'Thing', OWL + 'Nothing'
args = [a for a in sys.argv[1:] if not a.startswith('--')]
n = int(sys.argv[sys.argv.index('--examples') + 1]) if '--examples' in sys.argv else 15
if '--examples' in sys.argv:
    args.remove(str(n))
root, onto, reasoners = Path(args[0]), args[1], args[2:]


def load(r):
    d = json.load(gzip.open(root / 'out' / r / onto / 'cls' / 'canon.normalized.json.gz', 'rt'))
    if not d['consistent']:
        return False, set(), set()
    succ = {}
    for a, b in d['subsumptions']:
        succ.setdefault(a, set()).add(b)
    unsat = set(d['unsatisfiable'])
    # classes that reach owl:Nothing are unsatisfiable too
    closure = {}

    def sup(a):
        if a in closure:
            return closure[a]
        seen, stack = set(), [a]
        while stack:
            x = stack.pop()
            for y in succ.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        closure[a] = seen
        return seen
    for a in list(succ):
        if BOTTOM in sup(a):
            unsat.add(a)
    unsat -= {BOTTOM}
    pairs = {(a, b) for a in succ for b in sup(a) if a != b and a not in unsat and b not in (TOP, BOTTOM) and b not in unsat}
    return True, unsat, pairs


ans = {r: load(r) for r in reasoners}
base = reasoners[0]
for r in reasoners[1:]:
    (c1, u1, p1), (c2, u2, p2) = ans[base], ans[r]
    print(f'== {onto}: {base} vs {r}')
    if c1 != c2:
        print(f'  consistency differs: {base}={c1} {r}={c2}')
        continue
    for label, s in ((f'unsat only {base}', u1 - u2), (f'unsat only {r}', u2 - u1),
                     (f'subsumptions only {base}', p1 - p2), (f'subsumptions only {r}', p2 - p1)):
        print(f'  {label}: {len(s)}')
        for x in sorted(s)[:n]:
            print('    ', x if isinstance(x, str) else f'{x[0]}  <=  {x[1]}')
