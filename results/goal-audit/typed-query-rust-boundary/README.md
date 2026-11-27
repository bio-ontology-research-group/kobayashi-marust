# Explicit typed-query candidate publication in Rust

The public Rust API and `km check-query SOURCE QUERY --answer true|false` validate
an explicit Boolean candidate against the exact original source and query. The
shared checker process runtime rejects wrong answers, wrong source/query bindings,
malformed or duplicate response fields, nonzero checker exits and timeouts before
publishing anything. The request documents are never normalized or augmented by
Rust, preserving anonymous individuals, builtin spellings and the original rule
grounding domain.

The receipt records 67 native query controls and two binding unit tests, plus
38 general classification and 78 finite-cover preservation controls after sharing
the process/deadline code. The historical source overlay and logs are retained.
Run `python3 verify.py` to verify these records; `--current` additionally compares
the current source files to the frozen overlay. Runtime reproductions use
`engine/tests/typed_query_publication.py` and the two existing publication
harnesses named in the receipt.

This is candidate validation, not candidate production. It covers six explicit
query families and does not certify implicit row universes, direct-type
minimality, explanations, or all OWL API families. Existing extended-row strict
refusals remain. No Lean source, release gate or Java integration is changed by
this slice. The existing original-source Lean theorem, parser/native runtime and
configured checker executable remain the boundary described in
`docs/TYPED-QUERY-PUBLICATION.md`.
