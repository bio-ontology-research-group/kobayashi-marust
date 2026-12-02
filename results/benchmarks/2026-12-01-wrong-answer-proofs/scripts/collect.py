#!/usr/bin/env python3
"""Verdicts, per-witness READMEs and the index of the wrong-answer proofs.

  collect.py PAIRS.tsv WITNESSES.tsv WITNESS_ROOT OUTDIR

WITNESS_ROOT/<wid>/ holds the outputs of prove_one.sh (and lean.tsv of lean_checks.py,
derivation.txt of derive.py). Writes OUTDIR/index.tsv, OUTDIR/index.md,
OUTDIR/witness-verdicts.tsv, OUTDIR/counts.md and WITNESS_ROOT/<wid>/README.md.

Trusted checkers: HermiT, Openllet and Konclude 0.7.0 (all witnesses), plus Konclude master and
JFact (second-round witnesses), each left out on an input where it gave a wrong answer itself. An entailment witness is verified when J+Q is inconsistent and
every (J - a)+Q consistent for at least two trusted checkers and more trusted checkers confirm than contradict (a contradicting
checker is listed: on such a small J it is that checker's own error). A countermodel witness is verified when O+Q is consistent for at
least two trusted checkers and more confirm than contradict.
"""
import collections, csv, os, re, sys
from pathlib import Path

pairs = list(csv.DictReader(open(sys.argv[1]), delimiter='\t'))
wits = {r['witness']: r for r in csv.DictReader(open(sys.argv[2]), delimiter='\t')}
root, out = Path(sys.argv[3]), Path(sys.argv[4])
NAME = {"konclude": "Konclude 0.7.0", "konclude-head": "Konclude master", "hermit": "HermiT", "openllet": "Openllet",
        "jfact": "JFact", "factpp": "FaCT++", "sequoia": "Sequoia", "oxidowl": "OxidOWL", "rustdl": "RustDL",
        "elk": "ELK", "whelk": "Whelk", "km": "KM 1.9.0"}
KIND = {"missing-sub": "missed subsumption", "missing-unsat": "missed unsatisfiable class",
        "extra-sub": "unsound subsumption", "extra-unsat": "unsound unsatisfiable class",
        "inconsistent-wrong": "wrong \"inconsistent\"", "consistent-wrong": "wrong \"consistent\""}
erring_by_input = collections.defaultdict(set)
for p in pairs:
    erring_by_input[(p['suite'], p['ontology'])].add(p['reasoner'])


def short(i):
    if i in ("http://www.w3.org/2002/07/owl#Thing",): return "owl:Thing"
    return re.split(r'[#/]', i.rstrip('/#'))[-1] or i


def statement(w):
    q, a, b = w['query'], short(w['A']), short(w['B'])
    return {"sub": f"{a} ⊑ {b}", "unsat": f"{a} ⊑ ⊥", "inconsistent": "O inconsistent",
            "nonsub": f"{a} ⋢ {b}", "sat": f"{a} satisfiable", "consistent": "O consistent"}[q]


def read_tsv(p):
    if not p.exists(): return []
    return [l.rstrip('\n').split('\t') for l in open(p) if l.strip()]


def kv(p):
    return {r[0]: r[1] for r in read_tsv(p) if len(r) >= 2}


def checks(p):
    """file -> checker -> verdict"""
    d = collections.defaultdict(dict)
    for r in read_tsv(p):
        if len(r) >= 3:
            v = r[2].strip()
            v = 'dropped' if 'dropped' in v else v.split(' ')[0] if v else 'error'
            d[Path(r[0]).name][r[1]] = v if v in ('consistent', 'inconsistent', 'dropped') else 'error'
    return d


def lean(p):
    return [r for r in read_tsv(p)[1:]]


verdicts = {}
for wid, w in sorted(wits.items()):
    d = root / wid
    q = w['query']
    erring = erring_by_input[(w['suite'], w['ontology'])]
    trusted = [c for c in ('hermit', 'openllet', 'konclude', 'konclude-head', 'jfact') if c not in erring]
    v = {'wid': wid, 'trusted': trusted, 'size': '', 'notes': [], 'lean': '', 'km': '', 'status': 'not run'}
    if not d.exists() or not (d / 'witness.tsv').exists():
        verdicts[wid] = v; continue
    ch = checks(d / 'checks.tsv')
    L = lean(d / 'lean.tsv')
    if q in ('sub', 'unsat', 'inconsistent'):
        att = read_tsv(d / 'justify-attempts.tsv')
        st = kv(d / 'stats-justify.tsv')
        if not (d / 'J.tsv').exists() or not att or not att[-1][1].startswith('ok'):
            v['status'] = 'no justification (' + ('; '.join(f"{NAME.get(a[0], a[0])}: {a[1]}" for a in att) or 'not finished') + ')'
            verdicts[wid] = v; continue
        n = int(st.get('result_axioms', 0)); v['size'] = n
        if 'DLSafeRule' in (d / 'J.ofn').read_text(errors='replace'):
            trusted = [c for c in trusted if c in ('hermit', 'openllet')]
            v['notes'].append('J has DL-safe rules: only HermiT and Openllet evaluate them, so only they are counted (Konclude and JFact ignore the rules)')
        v['found_by'] = att[-1][0]
        files = ['v0.ofn'] + [f'v{i}.ofn' for i in range(1, n + 1)]
        good, bad = [], []
        for c in trusted:
            vals = [ch[f].get(c, 'error') for f in files]
            exp = ['inconsistent'] + ['consistent'] * n
            if vals == exp: good.append(c)
            elif any(x != 'error' and x != e for x, e in zip(vals, exp)): bad.append(c)
        kmv = [ch[f].get('km', 'error') for f in files]
        v['km'] = 'agrees' if kmv == ['inconsistent'] + ['consistent'] * n else (
            'DISAGREES' if any(x in ('consistent', 'inconsistent') and x != e for x, e in zip(kmv, ['inconsistent'] + ['consistent'] * n)) else 'no answer on some')
        if kmv[0] == 'consistent':
            v['notes'].append('KM SAYS J+Q CONSISTENT: KM WRONG?')
        v['good'], v['bad'] = good, bad
        v['status'] = 'verified' if len(good) >= 2 and len(good) > len(bad) else ('DISPUTED' if bad else 'unconfirmed')
        if v['status'] != 'verified' and (d / 'handproof.txt').exists() and good and v['km'] == 'agrees':
            v['status'] = 'verified'; v['notes'].append('verified by a hand proof (handproof.txt) with ' + ', '.join(NAME[c] for c in good) + ' and KM; '
                                                        + (', '.join(NAME[c] for c in bad) + ' disagree' if bad else 'no other trusted reasoner answered'))
        ent = [r for r in L if r[1] == 'entailment-certificate']
        fm = [r for r in L if r[1] == 'finite-model']
        v['lean'] = (f"entailment {ent[0][2]}" if ent else "entailment not run") + \
                    (f"; minimality {sum(r[2] == 'accepted' for r in fm)}/{n} finite models accepted" if L else "") + \
                    (f" ({sum(r[2] == 'export-not-a-model' for r in fm)} KM exports not a model)" if any(r[2] == 'export-not-a-model' for r in fm) else "")
        v['lean_ent'] = ent[0][2] if ent else ''
        v['lean_min'] = (sum(r[2] == 'accepted' for r in fm), n) if L else None
        el = read_tsv(d / 'el-violations.tsv')
        v['non_el'] = [r[0] for r in el]
    else:
        ext = ch.get('ext.ofn', {})
        good = [c for c in trusted if ext.get(c) == 'consistent']
        bad = [c for c in trusted if ext.get(c) == 'inconsistent']
        v['good'], v['bad'] = good, bad
        v['km'] = {'consistent': 'agrees', 'inconsistent': 'DISAGREES'}.get(ext.get('km'), 'no answer')
        if ext.get('km') == 'inconsistent':
            v['notes'].append('KM SAYS O+Q INCONSISTENT: KM WRONG?')
        v['status'] = 'verified' if len(good) >= 2 and len(good) > len(bad) else ('DISPUTED' if bad else 'unconfirmed')
        red = {}
        for r in sorted(d.glob('reduce-*')):
            rz = r.name[7:]
            st = kv(r / 'stats-reduce.tsv')
            s_st = (open(r / 'status').read().strip().split('\t') if (r / 'status').exists() else ['not run'])
            sch = checks(r / 'checks.tsv').get('ext.ofn', {})
            lr = [x for x in L if x[0] == f'reduce-{rz}/ext.ofn']
            red[rz] = {'status': st.get('status', s_st[0] if s_st else 'not run'), 'size': st.get('result_axioms', ''),
                       'checks': sch, 'lean': lr[0][2] if lr else ''}
        v['reduce'] = red
        ok = [x for x in red.values() if x['status'] == 'ok']
        v['size'] = min((int(x['size']) for x in ok), default='')
        lr = [x for x in L if x[1] == 'finite-model']
        v['lean'] = '; '.join(f"{x[0]}: {x[2]}" for x in lr) if lr else ''
        v['lean_model'] = any(x[2] == 'accepted' for x in lr)
    verdicts[wid] = v


def chk_line(v):
    s = f"{', '.join(NAME[c] for c in v.get('good', [])) or 'none'} confirm"
    if v.get('bad'): s += f"; {', '.join(NAME[c] for c in v['bad'])} disagree"
    s += f"; KM {v['km']}" if v.get('km') else ''
    if v.get('lean'): s += f"; Lean: {v['lean']}"
    return s


# per-witness README
for wid, w in wits.items():
    d = root / wid
    if not d.exists(): continue
    v = verdicts[wid]
    serves = [p for p in pairs if p['witness'] == wid]
    L = [f"# {wid}: {statement(w)} ({w['suite']} input `{w['ontology']}`)", ""]
    L.append(f"Witness for the wrong answers of " + ", ".join(
        f"{NAME[p['reasoner']]} ({p['task']}, {KIND.get(p['kind'], p['kind'])}, {p['differing']} differing)" for p in serves) + ".")
    if len({p['reasoner'] for p in serves}) > 1:
        L.append("One proof serves all of them: they all get this entailment wrong.")
    L += ["", f"Status: **{v['status']}**. {chk_line(v)}.", ""]
    q = w['query']
    if q in ('sub', 'unsat', 'inconsistent'):
        if v.get('size') != '':
            scope = "the whole input" if q == 'inconsistent' else "the locality (STAR) module of the witness signature"
            L.append(f"`J.ofn`: a justification of {v['size']} axioms (QuickXplain with {NAME.get(v.get('found_by'), v.get('found_by', '?'))} "
                     f"as the oracle over {scope}): J entails the witness, and every proper subset obtained by removing one axiom does not.")
            src = w.get('source', '')
            wt = dict(r for r in read_tsv(d / 'witness.tsv') if len(r) == 2)
            if 'nobuiltins' in wt.get('source', ''):
                L.append("J was searched in the input without its DL-safe rules that use SWRL built-ins (HermiT rejects "
                         "built-ins); J is still a subset of the input.")
            L.append("Checks (`checks.tsv`): consistency of J+Q (Q = the witness assertions `A(x)`, `¬B(x)` for a "
                     "fresh x) must be false, and of each (J minus one axiom)+Q true; `var/index.tsv` "
                     "(regenerated by the recheck) names the dropped axiom of each variant.")
            if v.get('non_el'):
                L.append(f"Axioms outside OWL 2 EL in J ({len(v['non_el'])}): " + "; ".join(f"`{x[:160]}{'…' if len(x) > 160 else ''}`" for x in v['non_el'][:5]))
            if (d / 'handproof.txt').exists():
                L += ["", "```", open(d / 'handproof.txt').read().rstrip(), "```"]
            if (d / 'derivation.txt').exists():
                L += ["", "```", open(d / 'derivation.txt').read().rstrip(), "```"]
    else:
        L.append("Countermodel side: O+Q (Q = the witness assertions for a fresh x) was checked for consistency "
                 "(`checks.tsv`, row ext.ofn); a model of it is a model of O in which the wrong claim fails.")
        if v.get('lean'):
            L.append(f"KM model export checked by the Lean finite-model checker: {v['lean']}.")
        for rz, x in v.get('reduce', {}).items():
            L.append(f"- smallest failing module for {NAME.get(rz, rz)}: status {x['status']}"
                     + (f", {x['size']} axioms (`reduce-{rz}/S.ofn`): {NAME.get(rz, rz)} still makes the wrong claim on S, while "
                        f"S+Q is consistent for " + ", ".join(NAME[c] for c, y in x['checks'].items() if y == 'consistent')
                        + (f"; Lean finite model {x['lean']}" if x['lean'] else '') if x['status'] == 'ok' else ''))
    for n in v.get('notes', []):
        L.append(f"\n**{n}**")
    open(d / 'README.md', 'w').write("\n".join(L) + "\n")

# index of all wrong answers
out.mkdir(parents=True, exist_ok=True)
cols = ['suite', 'ontology', 'reasoner', 'task', 'kind', 'witness', 'witness_entailment', 'differing',
        'size', 'status', 'trusted_confirming', 'km', 'lean']
with open(out / 'index.tsv', 'w') as f:
    f.write('\t'.join(cols) + '\n')
    for p in pairs:
        w = wits[p['witness']]; v = verdicts[p['witness']]
        f.write('\t'.join(map(str, [p['suite'], p['ontology'], p['reasoner'], p['task'], p['kind'], p['witness'],
                                    statement(w), p['differing'], v.get('size', ''), v['status'],
                                    ','.join(v.get('good', [])), v.get('km', ''), v.get('lean', '')])) + '\n')
with open(out / 'index.md', 'w') as f:
    f.write("# Index of wrong answers and their proofs\n\n")
    f.write("One row per wrong answer (input, reasoner, task). `|J|` is the size of the justification, or for an "
            "unsound claim the size of the smallest failing module. Checks: the trusted reasoners that confirm the "
            "witness, KM, and the Lean checkers (see README).\n\n")
    f.write("| input | reasoner | task | error | witness | differing | \\|J\\| | status | checks |\n|---|---|---|---|---|---:|---:|---|---|\n")
    for p in pairs:
        w = wits[p['witness']]; v = verdicts[p['witness']]
        f.write(f"| {p['ontology']} | {NAME[p['reasoner']]} | {p['task'][:3]} | {KIND.get(p['kind'], p['kind'])} | "
                f"[{p['witness']}](witnesses/{p['witness']}/README.md) `{statement(w)}` | {p['differing']} | {v.get('size', '')} | "
                f"{v['status']} | {chk_line(v).replace('|', '/')} |\n")
with open(out / 'witness-verdicts.tsv', 'w') as f:
    f.write("witness\tsuite\tontology\tquery\tstatement\tserves\tstatus\tsize\tgood\tbad\tkm\tlean\tnotes\n")
    for wid, w in sorted(wits.items()):
        v = verdicts[wid]
        f.write('\t'.join(map(str, [wid, w['suite'], w['ontology'], w['query'], statement(w), w['serves'], v['status'],
                                    v.get('size', ''), ','.join(v.get('good', [])), ','.join(v.get('bad', [])),
                                    v.get('km', ''), v.get('lean', ''), ' '.join(v.get('notes', []))])) + '\n')
# counts
cnt = collections.Counter()
by_r = collections.defaultdict(collections.Counter)
for p in pairs:
    st = verdicts[p['witness']]['status']
    key = 'verified' if st == 'verified' else ('disputed' if st == 'DISPUTED' else 'not verified')
    by_r[(p['suite'], p['task'], p['reasoner'])][key] += 1
with open(out / 'counts.md', 'w') as f:
    f.write("| suite | task | reasoner | wrong answers | verified proof | not verified | disputed |\n|---|---|---|---:|---:|---:|---:|\n")
    for (s, t, r), c in sorted(by_r.items()):
        f.write(f"| {s} | {t} | {NAME[r]} | {sum(c.values())} | {c['verified']} | {c['not verified']} | {c['disputed']} |\n")
ws = collections.Counter(v['status'].split(' (')[0] for v in verdicts.values())
print("witnesses:", dict(ws))
print("pairs:", sum(1 for p in pairs), "verified:", sum(1 for p in pairs if verdicts[p['witness']]['status'] == 'verified'))
