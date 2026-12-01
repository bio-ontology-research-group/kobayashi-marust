"""For every disputed answer, how does it differ from the reference answer? Untimed.

  bulk_diff.py <root> <cases.tsv> > answer-differences.tsv
cases.tsv: ontology<TAB>reasoner<TAB>reference reasoner. Columns out: consistency of both,
unsatisfiable classes only in the reasoner / only in the reference, subsumptions between
satisfiable named classes only in the reasoner (extra) / only in the reference (missing), the extra ones
whose classes are both satisfiable for the reference (strict_extra), and one example of each.
"""
import gzip, json, sys
from pathlib import Path
OWL = 'http://www.w3.org/2002/07/owl#'
TOP, BOTTOM = OWL + 'Thing', OWL + 'Nothing'
root = Path(sys.argv[1])
cache = {}
def load(r, o):
    if (r, o) in cache:
        return cache[(r, o)]
    d = json.load(gzip.open(root / 'out' / r / o / 'cls' / 'canon.normalized.json.gz', 'rt'))
    if not d['consistent']:
        res = (False, set(), set())
    else:
        succ = {}
        for a, b in d['subsumptions']:
            succ.setdefault(a, set()).add(b)
        clo = {}
        def sup(a):
            if a not in clo:
                seen, st = set(), [a]
                while st:
                    x = st.pop()
                    for y in succ.get(x, ()):
                        if y not in seen:
                            seen.add(y); st.append(y)
                clo[a] = seen
            return clo[a]
        unsat = set(d['unsatisfiable']) | {a for a in list(succ) if BOTTOM in sup(a)}
        unsat -= {BOTTOM}
        pairs = {(a, b) for a in succ if a not in unsat for b in sup(a) if b != a and b not in (TOP, BOTTOM) and b not in unsat}
        res = (True, unsat, pairs)
    cache.clear(); cache[(r, o)] = res
    return res
print('ontology\treasoner\treference\tconsistent\treference_consistent\tunsat_only_reasoner\tunsat_only_reference\textra_subsumptions\tmissing_subsumptions\tstrict_extra\texample_extra\texample_missing\texample_strict_extra')
for line in Path(sys.argv[2]).read_text().splitlines():
    o, r, ref = line.split('\t')
    try:
        c1, u1, p1 = load(r, o); c2, u2, p2 = load(ref, o)
        ex = sorted(p1 - p2)[:1]; mi = sorted(p2 - p1)[:1]
        strict = sorted((a, b) for a, b in p1 - p2 if a not in u2 and b not in u2)
        print('\t'.join(map(str, [o, r, ref, c1, c2, len(u1 - u2), len(u2 - u1), len(p1 - p2), len(p2 - p1), len(strict),
                                  ' <= '.join(ex[0]) if ex else '', ' <= '.join(mi[0]) if mi else '',
                                  ' <= '.join(strict[0]) if strict else ''])), flush=True)
    except Exception as e:
        print('\t'.join([o, r, ref, 'error', repr(e)[:100]]), flush=True)
