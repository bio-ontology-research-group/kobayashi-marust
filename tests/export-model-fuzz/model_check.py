#!/usr/bin/env python3
"""model_check.py ONTOLOGY.ofn EXPORT.jsonl : is the exported structure a model of the ontology?

Independent of KM: its own reader of OWL 2 functional syntax (object part) and its own evaluation.
Prints one line `VERDICT detail` and exits 0. Verdicts:
  MODEL          status ok/partial, "checked": true, no blocked elements, every axiom holds
  WRONG          status ok/partial and an axiom fails in the written structure (detail: the axiom and an element)
  UNVERIFIED     status ok/partial but not a finite checked structure ("checked" not true, blocked elements or
                 data values); detail says whether an axiom without roles already fails in it (LABEL-WRONG)
  REFUSED        status declined (no element may be written; otherwise WRONG)
  INCONSISTENT   status inconsistent
  UNSUPPORTED    the ontology uses a construct this script does not read (detail: which)
  NOFILE / BAD   no export, or not readable
Can be imported: verdict(ontology_text, export_text) -> (verdict, detail).
"""
import json, re, sys

OWL = 'http://www.w3.org/2002/07/owl#'
TOK = re.compile(r'"(?:[^"\\]|\\.)*"(?:\^\^[^\s()]+|@[\w-]+)?|<[^>]*>|[()]|[^\s()]+')


class Unsupported(Exception):
    pass


def parse(text):
    """Functional syntax -> (prefixes, list of axioms as nested lists [head, arg, ...])."""
    toks = TOK.findall(re.sub(r'(?m)^\s*#.*$', '', text))
    pos = 0

    def node():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if pos < len(toks) and toks[pos] == '(' and t not in '()':
            pos += 1
            args = []
            while toks[pos] != ')':
                args.append(node())
            pos += 1
            return [t] + args
        return t

    items = []
    while pos < len(toks):
        items.append(node())
    prefixes = {'owl:': OWL, 'xsd:': 'http://www.w3.org/2001/XMLSchema#',
                'rdf:': 'http://www.w3.org/1999/02/22-rdf-syntax-ns#', 'rdfs:': 'http://www.w3.org/2000/01/rdf-schema#'}
    axioms = []
    for it in items:
        if isinstance(it, list) and it[0] == 'Prefix':
            p, iri = it[1].split('=', 1)
            prefixes[p] = iri.strip('<>')
        elif isinstance(it, list) and it[0] == 'Ontology':
            axioms = [a for a in it[1:] if isinstance(a, list)]
    return prefixes, axioms


class Checker:
    def __init__(self, prefixes, export_lines):
        self.px = prefixes
        self.ids, self.cls, self.ind, self.edges = {}, [], {}, {}
        self.blocked, self.values, self.witness = 0, 0, []
        self.header = export_lines[0]
        for d in export_lines[1:]:
            k = d.get('kind')
            if k == 'element':
                self.ids[d['id']] = len(self.cls)
                self.cls.append(set(d.get('classes', [])))
                for a in d.get('individuals', []):
                    self.ind.setdefault(a, set()).add(self.ids[d['id']])
            elif k == 'blocked':
                self.blocked += 1
            elif k == 'value':
                self.values += 1
        for d in export_lines[1:]:
            k = d.get('kind')
            if k == 'edge':
                self.edges.setdefault(d['role'], set()).add((self.ids[d['from']], self.ids[d['to']]))
            elif k == 'same':
                for a in d['individuals']:
                    self.ind.setdefault(a, set()).add(self.ids[d['element']])
            elif k == 'witness':
                self.witness.append((d['class'], d['element']))
        self.n = len(self.cls)
        self.all = set(range(self.n))
        self.memo = {}
        self.labels_only = False  # refuse role constructs (for structures that are not finite models)

    def iri(self, t):
        if t.startswith('<'):
            return t[1:-1]
        m = re.match(r'[^:]*:', t)
        if m and m.group(0) in self.px:
            return self.px[m.group(0)] + t[m.end():]
        raise Unsupported('name ' + t)

    def role(self, r):
        if self.labels_only:
            raise Unsupported('role')
        if isinstance(r, list):
            if r[0] != 'ObjectInverseOf' or isinstance(r[1], list):
                raise Unsupported('role ' + r[0])
            return (self.iri(r[1]), True)
        i = self.iri(r)
        if i in (OWL + 'topObjectProperty', OWL + 'bottomObjectProperty'):
            raise Unsupported('universal role')
        return (i, False)

    def pairs(self, r):
        e = self.edges.get(r[0], set())
        return {(v, u) for u, v in e} if r[1] else e

    def succ(self, r):
        s = {}
        for u, v in self.pairs(r):
            s.setdefault(u, set()).add(v)
        return s

    def el(self, a):
        e = self.ind.get(self.iri(a))
        if not e:
            raise KeyError('individual %s has no element' % a)
        if len(e) > 1:
            raise KeyError('individual %s has %d elements' % (a, len(e)))
        return next(iter(e))

    def ext(self, c):
        key = json.dumps(c)
        if key not in self.memo:
            self.memo[key] = self._ext(c)
        return self.memo[key]

    def _ext(self, c):
        if not isinstance(c, list):
            i = self.iri(c)
            if i == OWL + 'Thing':
                return self.all
            if i == OWL + 'Nothing':
                return set()
            return {u for u in self.all if i in self.cls[u]}
        h, a = c[0], c[1:]
        if h == 'ObjectIntersectionOf':
            return set.intersection(*[self.ext(x) for x in a])
        if h == 'ObjectUnionOf':
            return set.union(*[self.ext(x) for x in a])
        if h == 'ObjectComplementOf':
            return self.all - self.ext(a[0])
        if h == 'ObjectOneOf':
            return {self.el(x) for x in a}
        if h == 'ObjectHasValue':
            v = self.el(a[1])
            return {u for u, w in self.pairs(self.role(a[0])) if w == v}
        if h == 'ObjectHasSelf':
            return {u for u, w in self.pairs(self.role(a[0])) if u == w}
        if h in ('ObjectSomeValuesFrom', 'ObjectAllValuesFrom'):
            f, s = self.ext(a[1]), self.succ(self.role(a[0]))
            if h == 'ObjectSomeValuesFrom':
                return {u for u in self.all if s.get(u, set()) & f}
            return {u for u in self.all if s.get(u, set()) <= f}
        if h in ('ObjectMinCardinality', 'ObjectMaxCardinality', 'ObjectExactCardinality'):
            k, s = int(a[0]), self.succ(self.role(a[1]))
            f = self.ext(a[2]) if len(a) > 2 else self.all
            cnt = lambda u: len(s.get(u, set()) & f)
            if h == 'ObjectMinCardinality':
                return {u for u in self.all if cnt(u) >= k}
            if h == 'ObjectMaxCardinality':
                return {u for u in self.all if cnt(u) <= k}
            return {u for u in self.all if cnt(u) == k}
        raise Unsupported(h)

    def axiom(self, ax):
        """None when it holds, else the name of an element (or a note) where it fails."""
        h, a = ax[0], ax[1:]
        e = lambda s: 'e%d' % min(s)
        if a and isinstance(a[0], list) and a[0][0] == 'Annotation':
            raise Unsupported('annotated axiom')
        if h in ('Declaration', 'AnnotationAssertion', 'SubAnnotationPropertyOf', 'AnnotationPropertyDomain',
                 'AnnotationPropertyRange', 'Import', 'Annotation'):
            return None
        if h == 'SubClassOf':
            bad = self.ext(a[0]) - self.ext(a[1])
            return e(bad) if bad else None
        if h == 'EquivalentClasses':
            for x in a[1:]:
                bad = self.ext(a[0]) ^ self.ext(x)
                if bad:
                    return e(bad)
            return None
        if h == 'DisjointClasses':
            for i in range(len(a)):
                for j in range(i + 1, len(a)):
                    bad = self.ext(a[i]) & self.ext(a[j])
                    if bad:
                        return e(bad)
            return None
        if h == 'DisjointUnion':
            parts = [self.ext(x) for x in a[1:]]
            bad = self.ext(a[0]) ^ set.union(*parts)
            for i in range(len(parts)):
                for j in range(i + 1, len(parts)):
                    bad |= parts[i] & parts[j]
            return e(bad) if bad else None
        if h == 'ClassAssertion':
            u = self.el(a[1])
            return None if u in self.ext(a[0]) else 'e%d' % u
        if h in ('SameIndividual', 'DifferentIndividuals'):
            es = [self.el(x) for x in a]
            ok = len(set(es)) == (1 if h == 'SameIndividual' else len(es))
            return None if ok else 'e%d' % es[0]
        if self.labels_only:
            raise Unsupported('role axiom')
        if h in ('ObjectPropertyAssertion', 'NegativeObjectPropertyAssertion'):
            u, v = self.el(a[1]), self.el(a[2])
            has = (u, v) in self.pairs(self.role(a[0]))
            return None if has == (h == 'ObjectPropertyAssertion') else 'e%d' % u
        if h == 'SubObjectPropertyOf':
            sup = self.pairs(self.role(a[1]))
            if isinstance(a[0], list) and a[0][0] == 'ObjectPropertyChain':
                cur = {(u, u) for u in self.all}
                for r in a[0][1:]:
                    s = self.succ(self.role(r))
                    cur = {(u, w) for u, v in cur for w in s.get(v, ())}
            else:
                cur = self.pairs(self.role(a[0]))
            bad = cur - sup
            return 'e%d' % min(bad)[0] if bad else None
        if h == 'EquivalentObjectProperties':
            for x in a[1:]:
                bad = self.pairs(self.role(a[0])) ^ self.pairs(self.role(x))
                if bad:
                    return 'e%d' % min(bad)[0]
            return None
        if h == 'InverseObjectProperties':
            bad = self.pairs(self.role(a[0])) ^ {(v, u) for u, v in self.pairs(self.role(a[1]))}
            return 'e%d' % min(bad)[0] if bad else None
        if h == 'DisjointObjectProperties':
            for i in range(len(a)):
                for j in range(i + 1, len(a)):
                    bad = self.pairs(self.role(a[i])) & self.pairs(self.role(a[j]))
                    if bad:
                        return 'e%d' % min(bad)[0]
            return None
        if h in ('ObjectPropertyDomain', 'ObjectPropertyRange'):
            p = self.pairs(self.role(a[0]))
            bad = {(u if h.endswith('Domain') else v) for u, v in p} - self.ext(a[1])
            return e(bad) if bad else None
        p = self.pairs(self.role(a[0])) if a and h.endswith('ObjectProperty') else None
        if p is None:
            raise Unsupported(h)
        if h == 'FunctionalObjectProperty':
            bad = {u for u, vs in self.succ(self.role(a[0])).items() if len(vs) > 1}
        elif h == 'InverseFunctionalObjectProperty':
            r = self.role(a[0])
            bad = {u for u, vs in self.succ((r[0], not r[1])).items() if len(vs) > 1}
        elif h == 'TransitiveObjectProperty':
            s = self.succ(self.role(a[0]))
            bad = {u for u, v in p for w in s.get(v, ()) if (u, w) not in p}
        elif h == 'SymmetricObjectProperty':
            bad = {u for u, v in p if (v, u) not in p}
        elif h == 'AsymmetricObjectProperty':
            bad = {u for u, v in p if (v, u) in p}
        elif h == 'ReflexiveObjectProperty':
            bad = {u for u in self.all if (u, u) not in p}
        elif h == 'IrreflexiveObjectProperty':
            bad = {u for u, v in p if u == v}
        else:
            raise Unsupported(h)
        return e(bad) if bad else None


def show(ax):
    return ax if not isinstance(ax, list) else '%s(%s)' % (ax[0], ' '.join(show(x) for x in ax[1:]))


def verdict(onto_text, export_text):
    try:
        lines = [json.loads(l) for l in export_text.splitlines() if l.strip()]
        head = lines[0]
        status = head.get('status')
    except Exception as x:
        return 'BAD', 'unreadable export: %s' % x
    kinds = {d.get('kind') for d in lines[1:]}
    if status == 'inconsistent':
        return 'INCONSISTENT', ''
    if status == 'declined':
        if kinds & {'element', 'edge', 'value', 'witness'}:
            return 'WRONG', 'a declined export has elements'
        return 'REFUSED', head.get('reason', '')[:300]
    if status not in ('ok', 'partial'):
        return 'BAD', 'status %s' % status
    try:
        prefixes, axioms = parse(onto_text)
        ck = Checker(prefixes, lines)
    except Exception as x:
        return 'BAD', 'unreadable: %r' % x
    finite = head.get('checked') is True and ck.blocked == 0 and head.get('blocked', 0) == 0 and ck.values == 0
    ck.labels_only = not finite
    if ck.n == 0:
        return 'WRONG', 'no elements'
    unsupported = None
    for ax in axioms:
        try:
            at = ck.axiom(ax)
        except Unsupported as x:
            unsupported = unsupported or str(x)
            continue
        except KeyError as x:
            if finite:
                return 'WRONG', str(x)
            continue
        if at is not None:
            if finite:
                return 'WRONG', '%s fails at %s' % (show(ax), at)
            return 'UNVERIFIED', 'LABEL-WRONG %s fails at %s; checked=%s blocked=%d values=%d' % (
                show(ax), at, head.get('checked'), ck.blocked, ck.values)
    if not finite:
        return 'UNVERIFIED', 'checked=%s blocked=%d values=%d note=%s' % (
            head.get('checked'), ck.blocked, ck.values, head.get('check_note'))
    for c, x in ck.witness:
        if x not in ck.ids or c not in ck.cls[ck.ids[x]]:
            return 'WRONG', 'witness %s of %s is not in the class' % (x, c)
    if unsupported:
        return 'UNSUPPORTED', unsupported
    return 'MODEL', '%d elements route=%s%s' % (ck.n, head.get('route'), ' folded=%s' % head['folded'] if 'folded' in head else '')


if __name__ == '__main__':
    try:
        exp = open(sys.argv[2]).read()
    except OSError:
        print('NOFILE')
        sys.exit(0)
    print(*verdict(open(sys.argv[1]).read(), exp))
