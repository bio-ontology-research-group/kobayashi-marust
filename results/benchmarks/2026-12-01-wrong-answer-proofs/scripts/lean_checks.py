#!/usr/bin/env python3
"""KM certificate checks for one witness directory (run where the Lean checkers are built).

  lean_checks.py KM LEAN_BIN_DIR WITNESS_DIR...

Entailment witnesses (J.ofn present):
  * entailment: `KM_LEAN_CHECKERS=LEAN_BIN_DIR KM_LEAN_CHECKERS_HT=1 km classify --lines --iris full J.ofn`;
    accepted when KM exits 0, no checker rejected, at least one publication checker accepted,
    and the published answer contains the witness (A <= B, A unsatisfiable, or inconsistent).
  * minimality: for every variant var/v<i>.ofn (J without axiom i, plus the witness
    assertions), KM's model export converted to a finite interpretation and checked by the
    Lean finite-model checker `km-owl-finite-model-check` against that variant: acceptance
    proves the variant consistent, i.e. J without axiom i does not entail the witness.
Countermodel witnesses: the same finite-model check for reduce-*/ext.ofn (the reduced
failing module plus the witness assertions) and for ext.ofn (whole ontology plus witness).
Writes WITNESS_DIR/lean.tsv (one row per check: object, check, result, detail) and, for the
countermodel witnesses, every accepted finite interpretation (km-finite-model-v1) as
model.json next to the file it is a model of.
"""
import gzip, json, os, re, shutil, subprocess, sys
from pathlib import Path

KM, LEAN = sys.argv[1], Path(sys.argv[2])
HERE = Path(__file__).resolve().parent
TOP, BOT = "http://www.w3.org/2002/07/owl#Thing", "http://www.w3.org/2002/07/owl#Nothing"
PUBLICATION = {"elc-cert-check", "cb-source-taxonomy-cert-check", "cb-source-production-taxonomy-check",
               "nominal-cb-input-check", "ht-taxonomy-cert-check", "ht-cert-check"}


def run(cmd, env=None, timeout=300):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return None, "", "timeout"


def entailment(d, w, tmp):
    env = dict(os.environ, KM_LEAN_CHECKERS=str(LEAN), KM_LEAN_CHECKERS_HT="1", TMPDIR=str(tmp))
    rc, out, err = run([KM, "classify", "--lines", "--iris", "full", str(d / "J.ofn")], env, 600)
    acc = sorted({m.group(1) for m in re.finditer(r"KM_LEAN_CHECK accepted family=\S+ checker=(\S+)", err)})
    rej = re.findall(r"KM_LEAN_CHECK rejected.*", err)
    cons = sub = None
    sup, unsat = {}, set()
    for line in out.splitlines():
        f = line.split("\t") if "\t" in line else line.split()
        if f[0] == "CONSISTENT":
            cons = f[1] == "1"
        elif f[0] == "SUB":
            sup.setdefault(f[1], set()).add(f[2])
        elif f[0] == "UNSAT":
            unsat.add(f[1])
    q, a, b = w["query"], w["A"], w["B"]
    if cons is None:
        holds = None
    elif q == "inconsistent":
        holds = not cons
    elif not cons:
        holds = True
    elif q == "unsat":
        holds = a in unsat
    else:
        holds = a in unsat or b == TOP or (a == TOP and False)
        if not holds:   # closure
            seen, st = set(), [a]
            while st:
                x = st.pop()
                for y in sup.get(x, ()):
                    if y not in seen:
                        seen.add(y); st.append(y)
            holds = b in seen
    pub = [c for c in acc if c in PUBLICATION]
    if rc == 0 and not rej and pub and holds:
        res = "accepted"
    elif rej or rc == 6:
        res = "REJECTED"
    elif holds is False:
        res = "KM-DOES-NOT-DERIVE"
    else:
        res = "cannot_check"
    detail = f"exit={rc} holds={holds} accepted={','.join(acc) or '-'}"
    cc = re.findall(r'cannot_check family=(\S+) .*?detail="([^"]*)"', err)
    if res != "accepted" and cc:
        detail += " cannot_check=" + "; ".join(f"{a}: {b[:80]}" for a, b in cc)
    return res, detail


def finite_model(src, tmp, save=None):
    """KM model export of src, converted, then the Lean finite-model check against src."""
    m = tmp / "m.jsonl"; fm = tmp / "fm.json"
    for f in (m, fm):
        if f.exists():
            f.unlink()
    rc, out, err = run([KM, "classify", "--lines", "--export-model", str(m), "--export-model-budget", "60", str(src)],
                       dict(os.environ, TMPDIR=str(tmp)), 600)
    if rc is None:
        return "cannot_check", "KM export timeout"
    if not m.exists():
        return "cannot_check", f"no export (exit {rc}) {err.strip()[-120:]}"
    head = json.loads(open(m).readline())
    if head.get("status") == "inconsistent":
        return "KM-SAYS-INCONSISTENT", "export status inconsistent"
    text = open(src, encoding="utf-8", errors="replace").read()
    if re.search(r'Data(Property|SomeValuesFrom|AllValuesFrom|HasValue|MinCardinality|MaxCardinality|ExactCardinality|Range)|DatatypeDefinition|HasKey|DLSafeRule', text):
        return "cannot_check", "source has data axioms or rules (the checker is object-only)"
    first = None
    for prune in ([], ["--prune"]):
        rc, _, err = run([sys.executable, str(HERE / "km_model_to_finite.py"), str(m), str(fm)] + prune)
        if rc != 0:
            res = ("cannot_check", "convert: " + err.strip()[-150:])
        else:
            rc, out, err = run([str(LEAN / "km-owl-finite-model-check"), str(src), str(fm)], timeout=600)
            n = json.load(open(fm))['domain_size']
            if rc == 0:
                if save:
                    shutil.copy(fm, save)
                return "accepted", f"{n} elements" + (" (the part connected to the named individuals; KM's full export was rejected)" if prune else "")
            res = (("export-not-a-model" if rc == 1 else "cannot_check"), (out + err).strip()[-200:])
        first = first or res
    return first[0], first[1] + "; connected part: " + res[1]


def main():
    for dd in sys.argv[3:]:
        d = Path(dd)
        w = dict(l.rstrip("\n").split("\t", 1) for l in open(d / "witness.tsv"))
        tmp = d / "lean-tmp"; tmp.mkdir(exist_ok=True)
        rows = []
        if (d / "J.ofn").exists() and (d / "var").exists():
            rows.append(("J", "entailment-certificate", *entailment(d, w, tmp)))
            vs = sorted((d / "var").glob("v*.ofn"), key=lambda p: int(p.stem[1:]))
            for v in vs:
                if v.stem == "v0":
                    continue
                rows.append((v.stem, "finite-model", *finite_model(v, tmp)))
        for r in sorted(d.glob("reduce-*/ext.ofn")):
            rows.append((str(r.relative_to(d)), "finite-model", *finite_model(r, tmp, r.parent / "model.json")))
        ext = d / "ext.ofn.gz"
        if ext.exists() and ext.stat().st_size < 2_000_000:
            e = tmp / "ext.ofn"
            with gzip.open(ext, "rb") as fi, open(e, "wb") as fo:
                shutil.copyfileobj(fi, fo)
            res, det = finite_model(e, tmp, d / "model.json")
            rows.append(("ext.ofn", "finite-model", res, det))
        with open(d / "lean.tsv", "w") as f:
            f.write("object\tcheck\tresult\tdetail\n")
            for r in rows:
                f.write("\t".join(x.replace("\t", " ").replace("\n", " ") for x in r) + "\n")
        shutil.rmtree(tmp, ignore_errors=True)
        print(d.name, " ".join(f"{r[0]}:{r[2]}" for r in rows[:3]), f"({len(rows)} checks)", flush=True)


main()
