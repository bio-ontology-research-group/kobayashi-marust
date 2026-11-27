# Rule and key type-query checks

Run `python3 lean/testdata/rule-type-rows/check.py CHECKER` against the freshly
built `km-owl-reference` executable.

The consistent rule fixture has no source named individuals. Its rule requires
B only of source named individuals, so asking about a fresh individual must
return false for B, true for Thing, and false for Nothing. This checks both
Boolean publication branches, built-in class semantics, and preservation of
the original rule domain. An inconsistent rule-containing source checks a
positive Nothing verdict. Existing frozen hints check negative queries over
named rule sources and object keys. Query inspection and data-key refusal are
also checked.

Each invocation is limited to one CPU, one Lean worker, 3 GiB virtual memory,
and 15 seconds. Lean reserves more than 2 GiB at startup, even with a 64 MiB
main stack, so a 2 GiB virtual limit fails before reading the source. These
small tests avoid unrestricted C2a model enumeration; larger true queries may
still exhaust the allowed resources and are not claimed to be operationally
complete.
