# Existing mode-off property-hierarchy refusal

The unfiltered Maven random differential suite stops at seed `20261117`, index `2`, family `dlsafe_swrl_rules`. The generated ontology is consistent. Calling `getTopObjectPropertyNode` invokes the existing existential-probe property hierarchy reduction, which adds inverse-property probes to a source containing a functional property and a rule whose derived class reaches a nominal.

Both the frozen debug executable used by the Java native tests and a preexisting optimized baseline refuse this request with:

> DL-safe rules reach class queries through a nominal ... 1 fenced construct(s) ... inverse+number(SHIQ)

The two Java probes reproduce the same outcome. The final replay uses **identical captured reduction bytes** under both binaries, with strict flags absent, identical lenient/datatype settings, one CPU and a 3 GiB address-space limit. Both exit `3` with the same refusal. Source and binary hashes are in the status records. The old optimized executable is solely a comparison; this does not identify it as the current release build.

[The generated source](seed-20261117-index-2.ofn) and [the exact failing reduction](inverse-probe-reduction.ofn) are retained. Reproduce the native refusal with either recorded executable using:

```sh
km classify --lines --lenient --unknown-datatypes=free --format functional \
  results/goal-audit/java-mode-off-refusal/inverse-probe-reduction.ofn
```

The diagnostic scripts contain the exact historical private paths. The Java probe is a minimal call from the failing generated case, not a rerun of all 200 differential ontologies. The source guard and test remain unchanged. This result establishes that the same refusal occurs with both binaries; it does not establish complete mode-off behavior, practical completeness, or a successful full Maven run.
