# Automatic role-rank synthesis evidence

The two new modules compute and verify ranks without annotations, completely
for the existing existential `StackRank` domain. They preserve the production
regularity predicate. See
[`ROLE-RANK-SYNTHESIS.md`](../../../docs/ROLE-RANK-SYNTHESIS.md) for the API and limits.

```sh
python3 results/goal-audit/rank-synthesis/verify.py
python3 results/goal-audit/rank-synthesis/verify.py --compile
```

The first command checks the source/evidence hashes and eight retained axiom
reports. The second compiles only the two new modules with the pinned toolchain,
one thread on core 6, and private project outputs. It uses the existing caches,
performs no Lake/native build, and never evaluates the exhaustive state list.
The recorded logs come from successful direct Lean compilations with those
flags. All eight endpoints use only standard approved axioms.

This evidence does not replace a clean transitive-dependency rebuild or the
full production release gates. No runtime adoption or performance improvement
is inferred from these proof checks.
