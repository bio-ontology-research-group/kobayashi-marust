# Integrated pattern/query proof root

On source `de9e30c4`, `lake build ContextCalculus` passes 9,045 jobs and the
whole-project audit checks 73,707 declarations using only the three allowed
foundational axioms. This registers the fresh-individual top proof, Boolean
finite-pattern cell proofs and additional query reductions in the root/gate.

This is a **proof-root build**, not a native executable rebuild or all five
release gates. The retained runner's historical internal stage name is
`full-build`; its actual final command builds only `ContextCalculus`. Native
integration remains separately recorded in `value-length-full-integration`.

Run `python3 results/goal-audit/pattern-query-root/verify.py`.
