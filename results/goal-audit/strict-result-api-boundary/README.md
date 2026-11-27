# Public extended-result and explanation API refusal

Both strict original-source classification modes now refuse the public Rust
`realize`, `classify_extended` and `explain` APIs before source reads, candidate
production or result shortcuts. These APIs lack a final original-source contract
for complete row extraction, explanation minimality and enumeration. A checked
intermediate taxonomy is insufficient to certify those final results.

Four compiled unit tests call the APIs directly. They cover 26 strict refusals
across both modes and every extended family / supported explanation query,
including configurations created before enabling strict mode. Two mode-off
controls still return the expected valid empty-source realization and explanation.
Run `python3 verify.py` to verify the historical source and test evidence.

This is fail-closed boundary protection, not full row or explanation certification.
The explicit six-family query checker is still available for individual candidate
Booleans. No Lean or Java source is changed here. The first compilation was
interrupted before running tests to ensure temporary files stayed in the project;
the completed run used `.work/strict-result-api-tmp` as TMPDIR.
