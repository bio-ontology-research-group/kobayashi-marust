# Checked finite-cover publication

The implementation commit in `validation.json` adds the explicitly enabled
`KM_FINITE_COVER_CHECK=1` classification mode. The original plain OFN snapshot,
source class list and complete result are checked independently in Lean before
publication. Checking failures refuse an answer, including unsupported inputs,
missing checkers, malformed acceptance output and timeouts.

All 78 new integration checks pass: 37 native candidate checks and 41 production
checks. The 72 existing model-certificate checks also pass, with 14 accepted
production SAT models. Five new publication capstones use only the three
permitted foundational axioms. Source and evidence hashes, final debug-binary
hashes and actual outputs are retained here.

The tests found and fixed two post-check changes to class names: an inconsistent
answer could reread source spellings, and full-name rendering could reinterpret
an ordinary IRI spelled `owl:Nothing` as the builtin class. Both are bypassed
only in checked mode. Declaration aliases, complete positive and negative rows,
forged sources/results and extra output/conversion refusals are covered.

Verify retained evidence from the repository root:

```sh
python3 results/goal-audit/finite-cover-publication/verify.py
```

For rebuilding/rerunning, use the commands in
[`FINITE-COVER-PUBLICATION.md`](../../../docs/FINITE-COVER-PUBLICATION.md).
The existing parser and native compiler remain trusted. This certifies the
accepted finite-cover classification fragment; it does not certify every
production result or finish unrestricted completeness or release gates.
