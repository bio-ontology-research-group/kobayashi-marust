Inputs of GitHub issue #15.

- `langstring-7.ofn`: the reporter's file, unchanged (7 individuals in the `ObjectOneOf`,
  `rdf:langString` in a `DataMinCardinality`). KM 2.1.5 with `--lenient` gave no answer in 110 s.
- `langstring-11.ofn`: the same with 11 individuals (the size of the reporter's table).

Expected with `--lenient` or `--unknown-datatypes=free`: consistent, no unsatisfiable class,
`Modifier` and `Numbered` below `Argument`, nothing else. Without a flag: exit 2, `rdf:langString`
is not a datatype of the OWL 2 datatype map. Used by `../issue15_langstring.rs`.
