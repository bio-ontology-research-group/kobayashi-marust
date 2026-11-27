# Integrated strong-role and query-publication candidate

Source a2f60d56 passes the complete 12,753-job build and a whole-project audit
of 71,353 declarations, allowing only propext, Classical.choice and Quot.sound.
The native suites pass 288 of 300 controls: 57/59 typed queries, 52/53 ordered
query batches, 0/9 Self queries, 28/28 string lengths, 15/15 refined strings,
37/37 rule classifications, 45/45 reference/admission checks, 40/40 ordinary
classifications, 8/8 ordinary normalized searches and 6/6 loop-free searches.
The twelve failed controls time out at 45 seconds; no answer is inferred.

The exact legacy datatype probe also passes in 0.269 seconds at the same
3 GiB limit, versus the previous 30-second timeout. It is a separate control.

The source archive and copied linked binaries were frozen before testing.
Development continued independently, so live_sources_unchanged is false;
executed harnesses and copied binary hashes are unchanged. The archive binds
the actual tested snapshot. The newer primary rule-classification fallback,
supported-concept and nominal-ownership repairs are absent here. This receipt
is a historical failed validation, not full release certification.
