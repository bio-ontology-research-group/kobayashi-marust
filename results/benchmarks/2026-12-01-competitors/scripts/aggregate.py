"""Summarise the competitor benchmark from the per-task records (out/<reasoner>/chunks/*.jsonl).

  aggregate.py <records dir> <manifest.tsv> <profiles.tsv|-> <output dir> [<input names file>]

Writes summary.md (tables), per-input.tsv (one row per input and reasoner),
disagreements-classification.tsv and disagreements-consistency.tsv.

Answers: a classification answer is (consistency, full-IRI closure fingerprint of
all subsumptions between named classes and the unsatisfiable classes) from the
protocol's canonicalizer; a consistency answer is true/false. KM has no
consistency-only command, so its consistency answer and time are those of its
classification run.

Majority: for every input, the answers of the voting reasoners that solved it,
one vote per reasoner (voters: every competitor except the EL reasoners ELK and
Whelk and except the unreleased Konclude master; KM never votes). An answer is the
majority answer if it has at least two votes and more votes than any other.
A voter is judged against the majority of the other voters (leave one out).
"""
import collections
import glob
import json
import statistics as st
import sys
from pathlib import Path

REC, MAN, PROF, OUT = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4])
ONLY = set(Path(sys.argv[5]).read_text().split()) if len(sys.argv) > 5 else None  # optional input subset (held-out 585)
OUT.mkdir(parents=True, exist_ok=True)
ORDER = ['km-head', 'km-1.8.0', 'km-1.7.0', 'km-owlapi', 'konclude', 'konclude-head', 'hermit', 'openllet', 'jfact', 'factpp', 'sequoia',
         'oxidowl', 'rustdl', 'elk', 'whelk']
NAMES = {'km-head': 'KM release-merge head', 'km-1.8.0': 'KM 1.8.0', 'km-1.7.0': 'KM 1.7.0', 'km-owlapi': 'KM via OWL API (Protégé plugin)', 'konclude': 'Konclude 0.7.0-1138',
         'konclude-head': 'Konclude master (unreleased)', 'hermit': 'HermiT 1.4.5.519', 'openllet': 'Openllet 2.6.5',
         'jfact': 'JFact 5.0.3', 'factpp': 'FaCT++ (d7f37735)', 'sequoia': 'Sequoia 0.6.1-alpha', 'oxidowl': 'OxidOWL 2.1.2',
         'rustdl': 'RustDL 0.4.44', 'elk': 'ELK 0.6.0', 'whelk': 'Whelk 2.0.0'}
FAMILY = {'km-head': 'km', 'km-1.8.0': 'km', 'km-1.7.0': 'km', 'km-owlapi': 'km', 'konclude': 'konclude', 'konclude-head': 'konclude'}
NONVOTING = {'km-head', 'km-1.8.0', 'km-1.7.0', 'km-owlapi', 'elk', 'whelk', 'konclude-head'}
inputs = [l.split('\t')[0] for l in MAN.read_text().splitlines()[1:] if l.strip()]
if ONLY is not None:
    inputs = [o for o in inputs if o in ONLY]
profile = {}
if PROF != '-' and Path(PROF).is_file():
    for l in Path(PROF).read_text().splitlines():
        f = l.split('\t')
        if len(f) >= 6 and f[1] in ('true', 'false'):
            profile[f[0]] = dict(el=f[1] == 'true', ql=f[2] == 'true', rl=f[3] == 'true', dl=f[4] == 'true', axioms=int(f[5]))

data = {}
for r in ORDER:
    rows = {}
    for f in glob.glob(str(REC / r / 'chunks' / '*.jsonl')):
        for line in open(f):
            if line.strip():
                x = json.loads(line)
                rows[x['ontology']] = x
    if rows:
        data[r] = rows
present = [r for r in ORDER if r in data]


def cls(r, o):
    """(status, wall s, peak bytes, answer) of the classification task."""
    x = data[r].get(o)
    if x is None:
        return ('not_run', None, None, None)
    c = x.get('cls', {})
    status, wall, peak = c.get('status', 'not_run'), c.get('wall_s'), c.get('peak_bytes')
    if r == 'oxidowl':
        # the hierarchy comes from `classification` (time and memory reported are that run's); its consistency
        # verdict comes from the separate -k run, so an input counts as solved only if both runs finished
        k = x.get('con', {})
        if status != 'solved' and k.get('status') in ('timeout', 'memout') and status not in ('timeout', 'memout'):
            status = k['status']
    return (status, wall, peak, c.get('answer') if status == 'solved' else None)


def con(r, o):
    x = data[r].get(o)
    if x is None:
        return ('not_run', None, None, None)
    if 'con' not in x:  # KM: from its classification run
        s, w, p, a = cls(r, o)
        return (s, w, p, None if a is None else ('inconsistent' if a == 'inconsistent' else 'consistent'))
    c = x['con']
    return (c.get('status', 'not_run'), c.get('wall_s'), c.get('peak_bytes'), c.get('answer') if c.get('status') == 'solved' else None)


def bucket(s):
    return s if s in ('solved', 'timeout', 'memout', 'not_run') else 'error'


def table(get, title):
    lines = [f'### {title}', '',
             '| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |',
             '|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in present:
        c = collections.Counter(bucket(get(r, o)[0]) for o in inputs)
        sol = [get(r, o) for o in inputs if get(r, o)[0] == 'solved']
        w = [x[1] for x in sol]
        m = [x[2] / 1048576 for x in sol if x[2]]
        lines.append(f"| {NAMES[r]} | {c['solved']} | {c['timeout']} | {c['memout']} | {c['error'] + c['not_run']} | "
                     f"{st.median(w):.2f} | {sum(w):,.0f} | {st.median(m):.0f} | {max(m):,.0f} |" if sol else f'| {NAMES[r]} | 0 | | | | | | | |')
    return lines


def pairwise(get, ref, title):
    lines = [f'### {title}', '', f'Inputs solved by both {NAMES[ref]} and the other reasoner; total time of each on that set.', '',
             '| reasoner | solved by both | total time, KM (s) | total time, other (s) | KM faster on |', '|---|---:|---:|---:|---:|']
    for r in present:
        if r == ref:
            continue
        both = [o for o in inputs if get(ref, o)[0] == 'solved' and get(r, o)[0] == 'solved']
        if not both:
            continue
        a = sum(get(ref, o)[1] for o in both)
        b = sum(get(r, o)[1] for o in both)
        f = sum(get(ref, o)[1] < get(r, o)[1] for o in both)
        lines.append(f'| {NAMES[r]} | {len(both)} | {a:,.0f} | {b:,.0f} | {f} |')
    return lines


def agreement(get, title, tsv):
    judged = collections.defaultdict(collections.Counter)
    rows = []
    for o in inputs:
        ans = {r: get(r, o)[3] for r in present if get(r, o)[0] == 'solved'}
        if len(set(ans.values())) <= 1:
            for r in ans:
                judged[r]['agree (all solvers same answer)'] += 1
            continue
        labels = {}
        for a in ans.values():
            labels.setdefault(a, 'ABCDEFGHIJ'[len(labels)])
        for r, a in ans.items():
            votes = collections.Counter(v for q, v in ans.items() if q not in NONVOTING and q != r)
            top = votes.most_common(2)
            maj = top[0][0] if top and top[0][1] >= 2 and (len(top) == 1 or top[0][1] > top[1][1]) else None
            if maj is None:
                if any(v == a for q, v in ans.items() if q != r and FAMILY.get(q) != FAMILY.get(r)):
                    judged[r]['no majority, shared with another reasoner'] += 1
                    verdict = 'no_majority_shared'
                else:
                    judged[r]['no majority, answer of its own'] += 1
                    verdict = 'no_majority_alone'
            elif a == maj:
                judged[r]['agrees with majority'] += 1
                verdict = 'majority'
            else:
                judged[r]['differs from majority'] += 1
                verdict = 'minority'
            rows.append((o, r, labels[a], a, verdict))
    lines = [f'### {title}', '',
             '| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority: shared | no majority: alone |',
             '|---|---:|---:|---:|---:|---:|---:|']
    for r in present:
        j = judged[r]
        lines.append(f"| {NAMES[r]} | {sum(j.values())} | {j['agree (all solvers same answer)']} | {j['agrees with majority']} | "
                     f"{j['differs from majority']} | {j['no majority, shared with another reasoner']} | {j['no majority, answer of its own']} |")
    with (OUT / tsv).open('w') as h:
        h.write('ontology\treasoner\tlabel\tanswer\tverdict\tel_profile\tlogical_axioms\n')
        for o, r, l, a, v in rows:
            p = profile.get(o, {})
            h.write(f"{o}\t{r}\t{l}\t{a}\t{v}\t{p.get('el', '')}\t{p.get('axioms', '')}\n")
    return lines, rows


md = ['# Results', '', f'{len(inputs)} inputs. Times are wall-clock seconds of the measured run, memory the peak resident '
      'memory of the process tree. Medians and totals are over the inputs the reasoner solved.', '']
md += table(cls, 'Classification') + ['']
md += table(con, 'Consistency') + ['']
for ref in ('km-head', 'km-1.8.0'):
    if ref in data:
        md += pairwise(cls, ref, f'Classification, {NAMES[ref]} against each reasoner') + ['']
a1, rows1 = agreement(cls, 'Classification answers', 'disagreements-classification.tsv')
a2, rows2 = agreement(con, 'Consistency answers', 'disagreements-consistency.tsv')
md += a1 + [''] + a2 + ['']
if profile:
    md += ['### ELK and Whelk inside and outside OWL 2 EL', '', '| reasoner | inputs | solved | differs from majority |', '|---|---|---:|---:|']
    for r in ('elk', 'whelk'):
        if r in data:
            for inside in (True, False):
                S = [o for o in inputs if profile.get(o, {}).get('el') is inside]
                sol = [o for o in S if cls(r, o)[0] == 'solved']
                bad = {o for o, q, l, a, v in rows1 if q == r and v == 'minority' and o in S}
                md.append(f"| {NAMES[r]} | {'in' if inside else 'outside'} OWL 2 EL ({len(S)}) | {len(sol)} | {len(bad)} |")
(OUT / 'summary.md').write_text('\n'.join(md) + '\n')
with (OUT / 'per-input.tsv').open('w') as h:
    h.write('ontology\treasoner\tcls_status\tcls_wall_s\tcls_peak_mib\tcls_answer\tcon_status\tcon_wall_s\tcon_peak_mib\tcon_answer\n')
    f = lambda v, s=1: '' if v is None else str(round(v / s, 3))
    for o in inputs:
        for r in present:
            a, b = cls(r, o), con(r, o)
            h.write('\t'.join([o, r, a[0], f(a[1]), f(a[2], 1048576), a[3] or '', b[0], f(b[1]), f(b[2], 1048576), b[3] or '']) + '\n')
print('\n'.join(md))
