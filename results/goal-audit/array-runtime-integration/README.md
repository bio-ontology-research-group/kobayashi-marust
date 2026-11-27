# Array counter integrated validation

The frozen full Lean build passes 12,685 jobs. All 28 string-length and all
15 refined-string cases pass. The two former 30-second consistency timeouts
finish in 1.20 and 1.12 seconds. The legacy SRIQD classification probe still
times out after 30 seconds; diagnostics localize that separate cost to
repeated oracle/type computations during alive-record construction.

General reference38, general publication40, ordinary search8 and loop-free
search6 controls pass. NEW rule query controls pass only6/14 and new rule
publication only35/37: every failure is an out-of-memory process result under
the 3GiB address limit, not a logical answer. Those failures remain open here.
This is not an all-passing integration or release result. Source bytes,
native hashes, failed cases and build evidence are preserved before fixes.
