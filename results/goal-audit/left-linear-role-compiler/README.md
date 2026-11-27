# One-sided mutually recursive role compiler

Three new Lean modules compile directly with 17 permitted-axiom capstones and
33 evaluated controls. The compiler covers positive unary/binary inclusions
whose second binary role is simple, including arbitrary mutual recursion.
Inverse roles and reflexive productions are supported. The previously omitted
six-role/four-inclusion example has an exact finite recognizer and an actual
1,604-clause encoding in the checked tests.

This is a source-language compiler foundation, not full OWL admission, a new
production fallback, or a complete release gate. The full source-scope issue
remains open. Logs and exact source hashes are retained in validation.json.
