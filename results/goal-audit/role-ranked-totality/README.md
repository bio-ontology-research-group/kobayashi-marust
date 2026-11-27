# Ranked role automata: reproducible proof evidence

The ranked domain now has a total finite state listing, a proved rank checker,
and a subsumption-preserving chain encoding using that listing. This is an
explicit sufficient domain, not a proof of completeness for every currently
accepted regular ontology. See `docs/ROLE-AUTOMATON-TOTALITY.md` for exact theorem
names, construction, and remaining obligations.

Run from the repository root:

```sh
python3 results/goal-audit/role-ranked-totality/verify.py
```

This verifies source/evidence hashes, checks reported axiom sets, and compares
all 14 legacy executable definitions and all 22 exported theorem statements
against the recorded baseline. The legacy definitions are textually unchanged;
theorems specialize the shared generic proof.

After shared Lean builds finish, rebuild with the existing pinned cache:

```sh
python3 results/goal-audit/role-ranked-totality/verify.py --compile
```

The script compiles each new module and the three direct legacy dependents
with one thread, writing outputs into the ignored project `.work` directory.
It does not modify shared build artifacts, download packages, run a native
state enumeration, or impose an unproved state bound.

`checked-theorems.log` retains the successful axiom reports for the current
sources and the subsequent Lake builds of nominal/self dependents. The first
checker attempt had elaboration errors that were corrected before its successful
standalone compile. A direct nominal-dependent check briefly encountered a
missing shared artifact during a concurrent Lake rebuild; the subsequent Lake
builds of both nominal and self modules succeeded. The retained final reports
contain only `propext`, `Classical.choice`, and `Quot.sound`.

No claim of practical performance, automatic rank synthesis, full-domain
regular-role completeness, or production adoption follows from these proofs.
No large state list was evaluated. Root/gate integration and the broader native
build are coordinated separately by the parent task.
