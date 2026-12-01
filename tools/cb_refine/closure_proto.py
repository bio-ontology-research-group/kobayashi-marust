#!/usr/bin/env python3
"""Prototype of the per-run CB certificate check (docs/CB-RUST-REFINEMENT.md).

Reads the terminal snapshot that `km engine` writes under KM_CB_LIVE_STATE
and checks, on the equality-free, individual-free fragment, the conditions of
the Lean theorem `ContextCalculus.CBAlg.completeness` (closure `ClosedG` and
the shape conditions `Shape`, with KM's order `rustLt`).  This script is the
executable specification used to find where the Rust state departs from the
Lean model before the Lean checker exists; it is not trusted for anything.

Usage: closure_proto.py SNAPSHOT.json [--verbose]
"""
import itertools
import json
import sys

X = (1 << 16) - 1
Y = X - 1
FTERM_BASE = 1 << 20
COMP_BASE = 1 << 22


class Unsupported(Exception):
    pass


def nt(t):
    """Context term other than x: 'y' or the Skolem index."""
    if t == Y:
        return 'y'
    if FTERM_BASE <= t < COMP_BASE:
        return t - FTERM_BASE
    raise Unsupported(f'term {t}')


def la(p):
    """Engine predicate (CbLivePred / CbLiveLit) -> local atom."""
    kind = p['kind']
    if kind == 'concept':
        t = p['first']
        return ('cx', p['iri']) if t == X else ('cn', p['iri'], nt(t))
    if kind == 'role':
        s, t = p['first'], p['second']
        if s == X and t != X:
            return ('out', p['iri'], nt(t))
        if t == X and s != X:
            return ('inn', p['iri'], nt(s))
        raise Unsupported(f'role atom {s},{t}')
    raise Unsupported(kind)


def ot(t):
    if t <= Y:
        return ('z', Y - t)
    if FTERM_BASE <= t < COMP_BASE:
        return ('f', t - FTERM_BASE)
    raise Unsupported(f'ontology term {t}')


def oa(p):
    kind = p['kind']
    if kind == 'concept':
        t = p['first']
        return ('cx', p['iri']) if t == X else ('cn', p['iri'], ot(t))
    if kind == 'role':
        s, t = p['first'], p['second']
        if s == X and t != X:
            return ('out', p['iri'], ot(t))
        if t == X and s != X:
            return ('inn', p['iri'], ot(s))
        raise Unsupported(f'ontology role atom {s},{t}')
    raise Unsupported(kind)


# ---- the order (Lean `rustLt` with every atom over y at the bottom) ----

def tr(n):
    return 0 if n == 'y' else n + 2


def mt(a):
    if a[0] == 'cx':
        return 1
    if a[0] == 'cn':
        return tr(a[2])
    return max(1, tr(a[2]))


def pr(a):
    return a[0] != 'cx' and a[2] == 'y'


def rkey(a):
    if a[0] == 'out':
        return (1, tr(a[2]), a[1])
    if a[0] == 'inn':
        return (tr(a[2]), 1, a[1])
    return (0, 0, 0)


def is_con(a):
    return a[0] in ('cx', 'cn')


def tie(a, b):
    ca, cb = is_con(a), is_con(b)
    if ca and cb:
        return False
    if ca and not cb:
        return True
    if cb and not ca:
        return False
    return rkey(a) < rkey(b)


def lt(a, b):
    pa, pb = pr(a), pr(b)
    if pa and not pb:
        return True
    if pa or pb:
        return False
    return mt(a) < mt(b) or (mt(a) == mt(b) and tie(a, b))


def is_v(a):
    return a[0] == 'cx' or a[2] == 'y'


def is_f(a, i):
    return a[0] != 'cx' and a[2] == i


def fidx(a):
    if a[0] == 'cx' or a[2] == 'y':
        return None
    return a[2]


def up(i, a):
    if a[0] == 'cx':
        return ('cn', a[1], i)
    if a[2] == 'y':
        if a[0] == 'cn':
            return ('cx', a[1])
        if a[0] == 'out':
            return ('inn', a[1], i)
        if a[0] == 'inn':
            return ('out', a[1], i)
    return a


def down(a):
    if a[0] != 'cx' and a[2] != 'y':
        if a[0] == 'cn':
            return ('cx', a[1])
        if a[0] == 'out':
            return ('inn', a[1], 'y')
        if a[0] == 'inn':
            return ('out', a[1], 'y')
    return a


def maxin(c, a):
    return a in c[1] and not any(lt(a, b) for b in c[1])


def subsumed(c, S):
    n, p = c
    return any(d[0] <= n and d[1] <= p for d in S)


def inst(sigma, a):
    if a[0] == 'cx':
        return a
    t = a[2]
    n = sigma[t[1]] if t[0] == 'z' else t[1]
    return (a[0], a[1], n)


def guarded(oc):
    body, head = oc
    for a in body:
        if a[0] != 'cx' and a[2][0] == 'f':
            return False
    for a in body + head:
        if a[0] != 'cx' and a[2][0] == 'z':
            j = a[2][1]
            if not any(g[0] in ('out', 'inn') and g[2] == ('z', j) for g in body):
                return False
    return True


def main():
    path = sys.argv[1]
    verbose = '--verbose' in sys.argv
    snap = json.load(open(path))
    fails = {}

    def fail(kind, msg):
        fails.setdefault(kind, []).append(msg)

    if snap['root_concept_order_mode'] != 'incomparable' or snap['non_root_concept_order_mode'] != 'incomparable':
        print('UNSUPPORTED order mode', snap['root_concept_order_mode'], snap['non_root_concept_order_mode'])
        return 3
    if snap['pending_messages'] or snap['message_truncated'] or snap['nominal_truncated']:
        print('UNSUPPORTED not quiescent')
        return 3
    try:
        O = [(tuple(oa(p) for p in c['body']), tuple(oa(p) for p in c['head'])) for c in snap['source_ontology']]
        arenas = [snap['ordinary_clause_arena'], snap['root_clause_arena']]

        def ctx_clause(root, cid):
            c = arenas[1 if root else 0][cid]
            return (frozenset(la(p) for p in c['body']), frozenset(la(p) for p in c['head']))

        ctxs = snap['contexts']
        S = []
        core = []
        succ = []
        roots = []
        for k, c in enumerate(ctxs):
            if c['nominal_ground']:
                raise Unsupported('ground context')
            S.append(set(ctx_clause(c['root'], cid) for cid in c['retained_clause_ids']))
            core.append(frozenset(la(p) for p in c['core']))
            sm = {}
            for e in c['successors']:
                lab = nt(e['label'])
                if lab in sm:
                    raise Unsupported('two successors for one label')
                sm[lab] = e['target_context']
            succ.append(sm)
            roots.append(c['root'])
    except Unsupported as e:
        print('UNSUPPORTED', e)
        return 3
    n = len(ctxs)
    offer = snap['rsucc_enabled']
    print(f'contexts {n} clauses {sum(len(s) for s in S)} ontology {len(O)} offer {offer}')

    for k, oc in enumerate(O):
        if not guarded(oc):
            fail('guarded', k)
    has_inn = any(a[0] == 'inn' for oc in O for a in oc[0] + oc[1])
    if not offer and has_inn:
        fail('offer', 'offer off but ontology has a backward role atom')

    # core
    for v in range(n):
        for a in core[v]:
            if not subsumed((frozenset(), frozenset([a])), S[v]):
                fail('core', (v, a))
    # coreFact
    for u in range(n):
        for i, v in succ[u].items():
            for a in core[v]:
                if not subsumed((frozenset(), frozenset([up(i, a)])), S[u]):
                    fail('coreFact', (u, i, v, a))
    # shape
    targets = set(v for u in range(n) for v in succ[u].values())
    for q in range(n):
        if roots[q]:
            if q in targets:
                fail('notTarget', q)
            for c in S[q]:
                if c[0]:
                    fail('rootBody', (q, c))
        else:
            for c in S[q]:
                for a in c[0]:
                    if not is_v(a):
                        fail('bodyV', (q, c))
            for a in core[q]:
                if not is_v(a):
                    fail('coreV', (q, a))
    # maximal atoms per context
    maxatoms = []
    for v in range(n):
        m = {}
        for c in S[v]:
            for a in c[1]:
                if maxin(c, a):
                    m.setdefault(a, []).append(c)
        maxatoms.append(m)
    # hyper
    hyper_checked = 0
    for v in range(n):
        terms = set()
        for a in maxatoms[v]:
            if a[0] != 'cx':
                terms.add(a[2])
        terms = sorted(terms, key=lambda t: (-1 if t == 'y' else t))
        syms = set((a[0], a[1]) for a in maxatoms[v])
        for k, oc in enumerate(O):
            body, head = oc
            if any((b[0], b[1]) not in syms for b in body):
                continue
            vs = sorted(set(a[2][1] for a in body + head if a[0] != 'cx' and a[2][0] == 'z'))
            for vals in itertools.product(terms, repeat=len(vs)):
                sigma = dict(zip(vs, vals))
                ib = sorted(set(inst(sigma, a) for a in body), key=repr)
                cands = [maxatoms[v].get(a, []) for a in ib]
                if any(not c for c in cands):
                    continue
                ih = frozenset(inst(sigma, a) for a in head)
                for prem in itertools.product(*cands):
                    if len(set(prem)) != len(prem):
                        continue
                    hyper_checked += 1
                    neg = frozenset().union(*[p[0] for p in prem]) if prem else frozenset()
                    pos = frozenset().union(*[p[1] - {a} for p, a in zip(prem, ib)]) if prem else frozenset()
                    res = (neg, pos | ih)
                    if not subsumed(res, S[v]):
                        fail('hyper', (v, k, sigma, res))
    # succ (generalised: covering clause)
    for u in range(n):
        for c in S[u]:
            for a in c[1]:
                i = fidx(a)
                if i is None or not maxin(c, a):
                    continue
                if i not in succ[u]:
                    fail('succ-edge', (u, c, a))
                    continue
                v = succ[u][i]
                da = down(a)
                if subsumed((frozenset([da]), frozenset([da])), S[v]):
                    continue
                ok = False
                for d in S[v]:
                    if not all(b == da or (is_v(b) and up(i, b) in c[1] - {a}) for b in d[1]):
                        continue
                    if not all(b == da or not lt(da, b) for b in d[1]):
                        continue
                    good = True
                    for b in d[0]:
                        if not is_v(b):
                            good = False
                            break
                        ub = up(i, b)
                        if not any(maxin(e, ub) and e[0] <= c[0] and (e[1] - {ub}) <= (c[1] - {a}) for e in S[u]):
                            good = False
                            break
                    if good:
                        ok = True
                        break
                if not ok:
                    fail('succ-cover', (u, i, v, c, a))
    # rsucc
    if offer:
        for u in range(n):
            for c in S[u]:
                for a in c[1]:
                    if a[0] == 'cx' and maxin(c, a):
                        h = ('cn', a[1], 'y')
                        for i, v in succ[u].items():
                            if not subsumed((frozenset([h]), frozenset([h])), S[v]):
                                fail('rsucc', (u, i, v, a))
    else:
        for v in range(n):
            for c in S[v]:
                for a in c[1]:
                    if (a[0] == 'inn' and a[2] != 'y') or (a[0] == 'out' and a[2] == 'y'):
                        fail('noOfferShape', (v, c))
    # pred
    pred_checked = 0
    for u in range(n):
        for i, v in succ[u].items():
            for c in S[v]:
                if not all(is_v(b) for b in c[0] | c[1]):
                    continue
                need = sorted(c[0] | core[v], key=repr)
                cands = [maxatoms[u].get(up(i, b), []) for b in need]
                if any(not x for x in cands):
                    continue
                for prem in itertools.product(*cands):
                    if len(set(prem)) != len(prem):
                        continue
                    pred_checked += 1
                    neg = frozenset().union(*[p[0] for p in prem]) if prem else frozenset()
                    pos = frozenset().union(*[p[1] - {up(i, b)} for p, b in zip(prem, need)]) if prem else frozenset()
                    pos = pos | frozenset(up(i, b) for b in c[1])
                    if not subsumed((neg, pos), S[u]):
                        fail('pred', (u, i, v, c, (neg, pos)))
    print(f'hyper instances {hyper_checked} pred instances {pred_checked}')
    if fails:
        for k, v in fails.items():
            print(f'FAIL {k}: {len(v)}')
            for x in v[: (20 if verbose else 3)]:
                print('   ', x)
        return 1
    print('ACCEPT')
    return 0


if __name__ == '__main__':
    sys.exit(main())
