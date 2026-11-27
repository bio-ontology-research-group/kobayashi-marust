# Strict serialized library publication boundary

Direct library calls previously bypassed CLI strict guards for normalized and
legacy source sessions and forced-route model export. Both session serializers
and both model writers now refuse either strict classification mode before any
input read, model resolution, output creation or truncation. Current source
sessions refuse finite-cover mode, whose contract covers outer classification;
general strict source sessions remain supported. Unsupervised worker CLIs refuse
both flags, while a private checked parent can still run candidate workers.

Run `python3 results/goal-audit/strict-serialized-api-boundary/verify.py --current`
to check the archived sources and regression evidence. Five direct API tests
cover 38 refusals and three mode-off outputs. The expanded native worker suite
covers standalone/multicall refusals, current/legacy session policy, mode-off
preservation and supervised original-source classification. Two private-context
tests and six nearby existing tests also pass.

The source archive and pre-repair direct-call outputs retain the repair's exact
scope. Mode-off outputs and raw internal candidate reasoning remain available.
These refusals do not certify the missing result families; see
`docs/CERTIFICATION-RELEASE-OBLIGATIONS.md`. No release workflow changed. Final
exact-source production gates remain a separate release requirement.
