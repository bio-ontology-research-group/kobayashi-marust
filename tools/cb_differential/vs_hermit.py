"""usage: vs_hermit.py KM_LINES_FILE HERMIT_JSON_FILE
Compares KM's --lines answer with the HermiT oracle's JSON (oracle/Oracle.java):
consistency, unsatisfiable classes, and the subsumptions between satisfiable
named classes up to transitivity. Prints SAME or DIFF lines.

Scales to very large outputs: no transitive closure is built. Each side's
edges are kept as a hashed set; an edge of one side that is not literally
in the other is checked by reachability in the other side's graph, with the
ancestor set of each strongly connected component computed at most once
(iterative Tarjan, memoised over the condensation). Cost is linear in the
edges plus the ancestor sets actually asked for."""
import json, sys

strip = lambda c: c.split(":")[-1].split("#")[-1].split("/")[-1]


def read_km(path):
    cons, uns, subs = True, set(), set()
    with open(path) as fh:
        for line in fh:
            l = line.split()
            if not l:
                continue
            if l[0] == "CONSISTENT" and len(l) > 1 and l[1] == "0":
                cons = False
            elif l[0] == "UNSAT" and len(l) > 1:
                uns.add(strip(l[1]))
            elif l[0] == "SUB" and len(l) > 2:
                subs.add((strip(l[1]), strip(l[2])))
    return cons, uns, subs


class Reach:
    """Reachability over a directed graph, ancestor sets memoised per SCC."""

    def __init__(self, edges):
        self.succ = {}
        for a, b in edges:
            if a != b:
                self.succ.setdefault(a, set()).add(b)
        self.comp, self.members, self.memo = {}, {}, {}
        self._scc()

    def _scc(self):  # iterative Tarjan
        index, low, onst, st, n = {}, {}, set(), [], 0
        for root in list(self.succ):
            if root in index:
                continue
            index[root] = low[root] = n; n += 1; st.append(root); onst.add(root)
            work = [(root, iter(self.succ.get(root, ())))]
            while work:
                v, it = work[-1]
                pushed = False
                for w in it:
                    if w not in index:
                        index[w] = low[w] = n; n += 1; st.append(w); onst.add(w)
                        work.append((w, iter(self.succ.get(w, ()))))
                        pushed = True
                        break
                    if w in onst:
                        low[v] = min(low[v], index[w])
                if pushed:
                    continue
                work.pop()
                if work:
                    u = work[-1][0]; low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    c = []
                    while True:
                        w = st.pop(); onst.discard(w); c.append(w); self.comp[w] = v
                        if w == v:
                            break
                    self.members[v] = c

    def up(self, a):
        """Every node reachable from a by a non-empty path."""
        if a not in self.comp:
            return frozenset()
        stack = [self.comp[a]]
        while stack:
            c = stack[-1]
            if c in self.memo:
                stack.pop(); continue
            pend = {self.comp[w] for m in self.members[c] for w in self.succ.get(m, ())
                    if self.comp[w] != c and self.comp[w] not in self.memo}
            if pend:
                stack.extend(pend); continue
            s = set(self.members[c]) if len(self.members[c]) > 1 else set()
            for m in self.members[c]:
                for w in self.succ.get(m, ()):
                    s.add(w)
                    if self.comp[w] != c:
                        s |= self.memo[self.comp[w]]
            self.memo[c] = frozenset(s)
            stack.pop()
        return self.memo[self.comp[a]]

    def has(self, a, b):
        return b in self.succ.get(a, ()) or b in self.up(a)


def main():
    kc, ku, ks = read_km(sys.argv[1])
    with open(sys.argv[2]) as fh:
        h = json.load(fh)
    hu = {strip(c) for c in h["unsatisfiable"]}
    hs = {(strip(a), strip(b)) for a, b in h["subsumptions"]}
    out = []
    if kc != h["consistent"]:
        out.append(f"consistent km={kc} hermit={h['consistent']}")
    elif kc:
        if ku != hu:
            out.append(f"unsat km-only={sorted(ku - hu)[:50]} hermit-only={sorted(hu - ku)[:50]}")
        u = ku | hu
        keep = lambda s: {(a, b) for a, b in s if a not in u and b != "Thing" and a != b}
        ka, ha = keep(ks), keep(hs)
        kr, hr = Reach(ks), Reach(hs)
        konly = sorted(e for e in ka - ha if not hr.has(*e))
        honly = sorted(e for e in ha - ka if not kr.has(*e))
        if konly or honly:
            out.append(f"sub km-only({len(konly)})={konly[:50]} "
                       f"hermit-only({len(honly)})={honly[:50]}")
    print("DIFF " + "; ".join(out) if out else "SAME")


if __name__ == "__main__":
    main()
