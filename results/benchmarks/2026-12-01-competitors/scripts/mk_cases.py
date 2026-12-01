"""cases.tsv for bulk_diff.py: every answer that differs from the reference answer of its input.
Reference: a voter holding the majority answer, else KM head, else Konclude master.
  mk_cases.py <disagreements-classification.tsv> > cases.tsv"""
import collections, csv, sys
rows = collections.defaultdict(dict)
for r in csv.DictReader(open(sys.argv[1]), delimiter='\t'):
    rows[r['ontology']][r['reasoner']] = r['answer']
VOTERS = ['konclude', 'hermit', 'openllet', 'jfact', 'factpp', 'sequoia', 'oxidowl', 'rustdl']
for o, d in sorted(rows.items()):
    top = collections.Counter(v for k, v in d.items() if k in VOTERS).most_common(2)
    maj = top[0][0] if top and top[0][1] >= 2 and (len(top) == 1 or top[0][1] > top[1][1]) else None
    ref = next(k for k in VOTERS if d.get(k) == maj) if maj else 'km-head' if 'km-head' in d else 'konclude-head' if 'konclude-head' in d else None
    if ref:
        for k, v in d.items():
            if v != d[ref] and k != ref:
                print(f'{o}\t{k}\t{ref}')
