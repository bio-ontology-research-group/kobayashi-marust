# Nominal ownership and unified classification publication

The full build passes 12,776 jobs with unchanged sources. Focused compiled
checks pass 244 of 244 cases after fixing four invalid production test inputs:
9 Self queries, 41 main classifications, 37 dedicated rule classifications,
37 rule classifications through the main interface, 38 Rust production cases,
22 retained-session cases and 60 output-format/route cases.

The first production run passed 34 of 38. The four failures correctly rejected
undeclared classes or an empty key; those were invalid OWL 2 DL fixtures, not
incorrect reasoning results. That run and its original source archive remain
intact. production-corrected.py and its separate 38/38 results use declared
entities and nonempty keys, against exactly the same copied binaries.

The source archive is the tested snapshot; later development can proceed
without changing those copies. Lean code is bound to 1621b366, Rust code to
2eea8915 and its recorded engine tree. Both key-query timeout controls remain
unfixed in this binary and were not repeated in this focused suite. The later
nominal-fact preparation is absent. This is not a full final-source release
gate or a new whole-project axiom audit.
