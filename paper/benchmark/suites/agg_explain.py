#!/usr/bin/env python3
"""Justification suite summary.

  agg_explain.py R OUTDIR

Reads R/justifications/out/<source>/<config>/result.json and R/justifications/queries/<source>/done.json.
A returned justification is *correct* when HermiT confirms all three: its axioms occur in the source module,
it entails the query, and dropping any one axiom loses the entailment (subset-minimal). For HermiT's own
output JFact gives the second opinion. Per query the *union* is the set of distinct correct justifications
found by any configuration (compared as sorted OWL API renderings). A configuration *missed* one when it
returned fewer than the limit (10) but not every justification of the union; it *claimed all* when it returned
without error (OWL Explanation) or with enumerationComplete true (KM). Missing one while claiming all is flagged.
Writes OUTDIR/per-query.csv, OUTDIR/summary.md and OUTDIR/flags.csv (wrong or missed answers).
"""
import collections
import csv
import json
import statistics as st
import sys
from pathlib import Path

R, OUT = Path(sys.argv[1]), Path(sys.argv[2])
OUT.mkdir(parents=True, exist_ok=True)
ORDER = ['km-1.9.0', 'km-1.9.0-maxax', 'km-owlapi-1.9.0', 'km-head', 'km-head-maxax', 'km-1.7.0', 'km-owlapi-head', 'km-owlapi-1.7.0', 'hermit', 'openllet', 'jfact', 'factpp', 'elk']
NAMES = {'km-1.9.0': 'KM 1.9.0, CLI (`km explain`)', 'km-1.9.0-maxax': 'KM 1.9.0, CLI with --max-axioms 4096', 'km-owlapi-1.9.0': 'KM 1.9.0, Protégé plugin (OWL Explanation API)', 'km-head': 'KM head, CLI (`km explain`)', 'km-head-maxax': 'KM head, CLI with --max-axioms 4096', 'km-1.7.0': 'KM 1.7.0, CLI', 'km-owlapi-head': 'KM head, Protégé plugin (OWL Explanation API)',
         'km-owlapi-1.7.0': 'KM 1.7.0, Protégé plugin', 'hermit': 'OWL Explanation + HermiT', 'openllet': 'OWL Explanation + Openllet',
         'jfact': 'OWL Explanation + JFact', 'factpp': 'OWL Explanation + FaCT++', 'elk': 'OWL Explanation + ELK'}
LIMIT = 10
kinds = {}
for d in (R / 'justifications/queries').iterdir():
    if (d / 'done.json').exists():
        kinds[d.name] = json.loads((d / 'done.json').read_text()).get('kind', '?')
res = {}
for f in (R / 'justifications/out').glob('*/*/result.json'):
    x = json.loads(f.read_text())
    for q in x['queries']:
        res[(x['source'], q['query'], x['config'])] = q
present = [c for c in ORDER if any(k[2] == c for k in res)]
queries = sorted({(s, q) for s, q, _ in res})


def judge(q):
    """list of (rendering, correct, reason) of the returned justifications"""
    out = []
    v = q.get('verification', {})
    h = v.get('hermit', [])
    second = v.get('jfact')
    for i, row in enumerate(h):
        ok = row['in_source'] == 'true' and row['entailed'] == 'true' and row['minimal'] == 'true'
        reason = '' if ok else ('error' if row.get('error') else 'not in source' if row['in_source'] != 'true'
                                else 'not entailed' if row['entailed'] != 'true' else 'not minimal')
        if second is not None and i < len(second):
            s2 = second[i]
            ok2 = s2['in_source'] == 'true' and s2['entailed'] == 'true' and s2['minimal'] == 'true'
            if ok2 != ok:
                reason = (reason + '; ' if reason else '') + 'HermiT and JFact disagree'
        out.append((row.get('axioms', ''), ok, reason))
    return out


rows, flags = [], []
union = {}
for s, qq in queries:
    u = set()
    for c in present:
        q = res.get((s, qq, c))
        if q:
            u |= {a for a, ok, _ in judge(q) if ok}
    union[(s, qq)] = u
for s, qq in queries:
    u = union[(s, qq)]
    for c in present:
        q = res.get((s, qq, c))
        if not q:
            continue
        j = judge(q)
        good = {a for a, ok, _ in j if ok}
        bad = collections.Counter(r for _, ok, r in j if not ok)
        km = q.get('km') or {}
        # every OWL Explanation run that returns fewer than LIMIT without an exception claims to have found all;
        # KM says so explicitly (enumerationComplete) and otherwise reports that its check budget ran out
        claims_all = q.get('status') == 'solved' and len(j) < LIMIT and (km.get('enumerationComplete', True) is not False)
        missed = len(u - good) if q.get('status') == 'solved' and len(j) < LIMIT else 0
        row = dict(source=s, kind=kinds.get(s, '?'), query=qq, sub=q['sub'], super=q['super'], module_axioms=q['module_axioms'],
                   config=c, status=q.get('status'), wall_s=q.get('wall_s'), explain_s=q.get('explain_s'),
                   peak_mib=(q.get('peak_bytes') or 0) / 1048576, found=len(j), correct=len(good),
                   not_minimal=bad['not minimal'], not_entailed=bad['not entailed'], not_in_source=bad['not in source'],
                   check_error=sum(v for k, v in bad.items() if k not in ('not minimal', 'not entailed', 'not in source')),
                   union=len(u), missed=missed, km_enumeration_complete=km.get('enumerationComplete'),
                   claims_all=claims_all, missed_despite_claim=missed if claims_all else 0,
                   km_check_budget_exhausted=km.get('checkLimitReached'))
        rows.append(row)
        if bad or (missed and claims_all):
            flags.append(dict(row, reasons='; '.join(f'{k}: {v}' for k, v in bad.items())))
cols = ['source', 'kind', 'query', 'sub', 'super', 'module_axioms', 'config', 'status', 'wall_s', 'explain_s', 'peak_mib', 'found',
        'correct', 'not_minimal', 'not_entailed', 'not_in_source', 'check_error', 'union', 'missed', 'km_enumeration_complete',
        'claims_all', 'missed_despite_claim', 'km_check_budget_exhausted']
for name, data, extra in (('per-query.csv', rows, []), ('flags.csv', flags, ['reasons'])):
    with (OUT / name).open('w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=cols + extra, extrasaction='ignore')
        w.writeheader()
        for r in data:
            w.writerow({k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})


def by(c, kind=None):
    return [r for r in rows if r['config'] == c and (kind is None or r['kind'] == kind)]


md = [f'{len(queries)} queries from {len(set(s for s, _ in queries))} sources; up to {LIMIT} justifications per query; '
      'input of every run: the STAR module of the query (2-256 logical axioms). Times: wall-clock seconds of the whole '
      'process (JVM start and ontology loading included); for the Java tools the generator call alone is also shown.', '']
for kind in [None] + sorted(set(kinds.values())):
    sel = lambda c: by(c, kind)
    md += [f"### {'All queries' if kind is None else 'Sources: ' + kind}", '',
           '| configuration | queries | answered | timeout | error | median time (s) | median generator time (s) | justifications returned | correct | not minimal | not entailed | queries with fewer than all (said so) | queries with fewer than all (claimed all) |',
           '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for c in present:
        rr = sel(c)
        if not rr:
            continue
        b = collections.Counter(r['status'] for r in rr)
        sol = [r for r in rr if r['status'] == 'solved']
        w = [r['wall_s'] for r in sol]
        e = [r['explain_s'] for r in sol if r['explain_s'] is not None]
        f = lambda v: f'{st.median(v):.2f}' if v else '-'
        md.append(f"| {NAMES[c]} | {len(rr)} | {b['solved']} | {b['timeout']} | {len(rr) - b['solved'] - b['timeout']} | "
                  f"{f(w)} | {f(e)} | {sum(r['found'] for r in rr)} | {sum(r['correct'] for r in rr)} | "
                  f"{sum(r['not_minimal'] for r in rr)} | {sum(r['not_entailed'] for r in rr)} | "
                  f"{sum(r['missed'] > 0 and not r['claims_all'] for r in rr)} | {sum(r['missed_despite_claim'] > 0 for r in rr)} |")
    md.append('')
# paired time
md += ['### Time on queries answered by both, against KM head (CLI)', '',
       '| configuration | common queries | total KM head (s) | total other (s) | KM head faster on |', '|---|---:|---:|---:|---:|']
K = {(r['source'], r['query']): r['wall_s'] for r in by('km-head') if r['status'] == 'solved'}
for c in present:
    if c == 'km-head':
        continue
    O = {(r['source'], r['query']): r['wall_s'] for r in by(c) if r['status'] == 'solved'}
    both = sorted(set(K) & set(O))
    if both:
        md.append(f"| {NAMES[c]} | {len(both)} | {sum(K[k] for k in both):,.1f} | {sum(O[k] for k in both):,.1f} | "
                  f"{sum(K[k] < O[k] for k in both)} |")
(OUT / 'summary.md').write_text('\n'.join(md) + '\n')
print('\n'.join(md))
