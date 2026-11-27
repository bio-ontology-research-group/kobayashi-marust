# Whole-call checker deadline

A real wrapper reproduction showed that a 50 ms checker budget took about
2.04 seconds when a descendant held stdout/stderr. If the wrapper exited zero
first, the old runtime even returned acceptance after that delay. Repeated
recognized startup failures took about 5.51 seconds with the same 50 ms budget.
The before records are retained here; they demonstrate deadline violations,
not a wrong semantic answer for the supplied tautological query.

Unix checker children now own a process group. Nonblocking pipe collection shares
the deadline with process completion and never joins a blocked reader thread.
The leader stays unreaped until collection finishes, reserving its group identity
for timeout cleanup. Timeout kills the group and returns a non-success status,
including when the leader already exited zero. Deliberately detached descendants
are outside that group; they cannot delay collection and the regression harness
cleans its detached child explicitly. The non-Unix channel fallback is bounded
but was not runtime-tested here.

Startup retries and backoff share one monotonic call budget. Without a configured
budget the historical finite retry schedule remains. Normal successful output and
checker rejection protocols are unchanged.

Eight compiled runtime tests and six native command tests pass. The native
50 ms startup-retry and 100 ms pipe budgets complete with small command-startup
overhead; every timeout publishes no answer. All 67 query, 38 classification and
78 finite-cover preservation controls pass against the same final binary hash.
The exact-source final rebuild was byte-identical to the binary used for those
preservation controls. Run `python3 verify.py` for historical evidence, or
`--current` to compare the frozen source overlay as well.

Two test corrections are retained: a disappearing `/proc` entry can report ESRCH
as well as ENOENT; and the final startup attempt can legitimately time out with
SIGKILL rather than retaining a preceding SIGABRT. Neither correction changes
production acceptance behavior. No Lean theorem or Java implementation changed
in this slice; this is bounded process supervision, not broader logical coverage.
