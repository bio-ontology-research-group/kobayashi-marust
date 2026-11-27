# Certified negative rows for DL-safe rules and object keys

The ordinary `km-owl-reference --procedure sroiq-hint --row ...` and
`--batch ...` interfaces now accept all existing negative row forms for an
ontology with DL-safe rules or object keys. Previously those interfaces
accepted only consistency for these sources; the separate witness interface
already supported some rule queries.

Supported row forms are `nontype C a`, `nonsame a b`, `nonsub A B`,
`nondiff a b`, `nonrole r a b`, `nonnrole r a b`, `nonsubs A B1 B2 ...`,
`nontypes a C1 C2 ...`, and `consistent`. A successful row means that a
checked model witnesses the requested negative answer, or consistency.
The existing built-in-name checks apply unchanged. `--print-index`,
`--print-clauses`, and `--check` use the same row-specific translation as
the hint check. `--row-file` reads the requested row from that file and
takes precedence over `--row`, matching the rule-free interface; it cannot
silently substitute the consistency row.

The order of transformations matters. `rulesOntoK` first encodes keys and
grounds rules over the original named individuals. Only then does the row
translation add its counterexample witnesses. Grounding after adding a
fresh individual would enlarge the range of DL-safe variables and could
lose valid negative answers.

`ContextCalculus/OWLFrontend/RuleHintRows.lean` states each result for the
original rule ontology, for every interpretation of rule built-ins and
`xsd:pattern`. `rulesHintRowAns_sound` composes the existing hint-row
soundness proof with `modelR_of_rulesOntoK`; `holdsR_of_models` transports
all row forms through the unchanged interpretation. Optional edge
strengthening uses `model_of_edgeOff`. `rulesHintRowsB_eq` proves that the
batched implementation has the same results as checking hints one by one.
Four additional `rulesHintNon...C_sound` corollaries interpret class names
through `clsOf`, so permitted uses of `owl:Thing` and `owl:Nothing` retain
their OWL meaning. The routing certification gate audits all eight theorem
dependencies.

This extends certificate coverage; it does not prove that a suitable model
can always be produced. The existing rule-instance limit and grammar still
apply, including refusal of data keys and ungroundable data-variable or
built-in instances. Positive query answers, Rust frontend equivalence, and
completeness of the full reasoner are separate obligations.
