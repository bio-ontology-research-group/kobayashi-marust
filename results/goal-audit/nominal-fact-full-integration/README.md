# Nominal propagation: integrated validation

The full 12,788-job Lean build and all 472 native controls pass on the archived source. The aggregate axiom audit covers 71,916 imported project declarations and permits only `propext`, `Classical.choice`, and `Quot.sound`. Run `python3 results/goal-audit/nominal-fact-full-integration/verify.py` to check the source, build and result bindings.

The Lean source commit is `70fb0533`; the Rust producer remains the earlier `2eea8915` engine tree. Exact binaries were copied before testing and their hashes are retained. The 14 original-source rule controls ran immediately after the focused native build, with exactly the same rule executable as the complete build; the subsequent run adds 458 controls. Key equality takes 0.356 seconds and fresh-individual key exclusion takes 0.590 seconds, against previous 45-second timeouts. No timeout was interpreted as an answer.

The subsequent controls cover single queries (59), query batches (53), Self queries (9), string lengths (28), refined strings (15), dedicated rule publication (37), reference reasoning (45), primary publication (41), ordinary search (8), loop-free search (6), rules through the primary checker (37), production classification (38), retained updates (22), and rendering (60).

The initial runner setup failed before tests because of a missing Python list separator; its error log is retained. The corrected runner and all result logs are included. Earlier semantic/runtime failures remain in their separate receipts.

This is an integrated checkpoint, not an exact-final-release five-gate pass. New Rust worker boundaries, Java original-source query publication, broader datatype coverage and the full accepted-input completeness question remain separate work. The whole-project audit covers only modules imported by the aggregate; the new CFG and finite-pattern investigations were not imported at this checkpoint.
