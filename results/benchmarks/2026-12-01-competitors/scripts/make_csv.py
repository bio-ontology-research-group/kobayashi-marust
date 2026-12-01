"""One CSV row per input, reasoner and task (classification, consistency).

  make_csv.py <per-input.tsv> <per-run-categories.tsv> <disagreements dir> <held-out names file> <out.csv>

outcome: solved | timeout | memout | refused | error | not_run
  refused: the reasoner said it does not support the input or gave an answer it marks incomplete
  error:   any other failure (crash, exception, malformed output)
detail:   the failure category from categorize.py
answer:   'inconsistent', or 'consistent:' + the first 20 hex digits of the full-IRI closure fingerprint
          (classification) / 'consistent' (consistency)
check:    agreement verdict from aggregate.py (all_same, majority, minority, no_majority_shared, no_majority_alone)
For KM (no consistency-only command) the consistency row repeats its classification run.
"""
import csv
import sys

per, cats, dis, held, out = sys.argv[1:6]
REFUSED = ('unsupported construct', 'incomplete answer (declined)', 'answer rejected: incomplete or dropped axioms',
           'literal rejected as malformed')
cat = {}
for r in csv.DictReader(open(cats), delimiter='\t'):
    cat[(r['ontology'], r['reasoner'], {'cls': 'classification', 'con': 'consistency'}.get(r['task'], r['task']))] = r['category']
verdict = {}
for task, f in (('classification', 'disagreements-classification.tsv'), ('consistency', 'disagreements-consistency.tsv')):
    for r in csv.DictReader(open(dis + '/' + f), delimiter='\t'):
        verdict[(r['ontology'], r['reasoner'], task)] = r['verdict']
heldout = set(open(held).read().split())
with open(out, 'w', newline='') as h:
    w = csv.writer(h)
    w.writerow(['ontology', 'in_held_out_585', 'reasoner', 'task', 'outcome', 'detail', 'wall_s', 'peak_mib', 'answer', 'check'])
    for r in csv.DictReader(open(per), delimiter='\t'):
        for task, p in (('classification', 'cls'), ('consistency', 'con')):
            st = r[p + '_status']
            detail = ''
            if st in ('solved', 'timeout', 'memout', 'not_run'):
                outcome = st
            else:
                detail = cat.get((r['ontology'], r['reasoner'], task)) or cat.get((r['ontology'], r['reasoner'], 'classification'), st)
                outcome = 'refused' if detail in REFUSED else 'timeout' if 'did not finish' in detail else 'error'
            check = '' if st != 'solved' else verdict.get((r['ontology'], r['reasoner'], task), 'all_same')
            w.writerow([r['ontology'], r['ontology'] in heldout, r['reasoner'], task, outcome, detail,
                        r[p + '_wall_s'], r[p + '_peak_mib'], r[p + '_answer'], check])
