# Source Self queries and loop-free small-core checks

These nine native controls cover source role loops queried through `ObjectHasSelf`, which makes the counterexample inconsistent; absent Self facts, which have a consistent counterexample; forged Booleans; inverse properties; and typed anonymous individuals. They use exact source/query/Boolean binding through the existing independent typed-query publication protocol.

Run after integrating and building the proved checked C2a loop-free specialization:

```sh
python3 lean/testdata/general-query-self/check.py --cpu 4
```

Each process has 3 GiB address space, one CPU/thread and 45 seconds. Evidence in `.work/general-query-self-native/results.json` binds the executable hash and records every output/exit/time. A timeout or resource failure fails the test and is never a semantic negative answer. These controls were added after the initial 59 single-query and 53 batch-query controls; those suites did not contain this positive Self implication.

`SRIQN/C2aLoopFreeSearchTests.lean` separately checks five interpreted 43-concept controls, including empty exclusions, both directed role exclusions, SAT and UNSAT. `C2aLoopFreeBound` proves that every actual numbered core diagonal inherits the source model's missing role loops; the argument does not rely on nominal-name loop restrictions alone.
