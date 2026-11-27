# Isolated query installation smoke

A private query-only installation containing the frozen Rust binary, independent Lean checker and `km-query` launcher passes seven controls. The checkout, Lean cache and Lean toolchain are hidden with mount isolation; the process receives a clean environment and private home, working and temporary directories outside the checkout. The executables require only the recorded system libraries at runtime.

True and false inclusions, preservation of the original DL-safe named domain, and explicit unsupported-query refusal pass. Removing the installed checker refuses an answer even though development checkers exist outside the visible mounts. Replacing it with the actual older candidate-only checker also refuses; restoring the verified checker succeeds. Input text and the complete five-field output are checked exactly, and both installed binaries retain their original hashes after the tests.

This demonstrates installed discovery and refusal for the explicit query command. It is not a packaged release: classification checkers, Java installation, all other advertised output families, a version-bound complete bundle and final-source five-gate receipts remain separate obligations. An outdated checker implementing an identical protocol is not detected by version negotiation; the retained stale control tests an actual older checker without decision-mode support. A release bundle still needs a source/version-bound verified artifact manifest.

Run `python3 results/goal-audit/installed-query-decision/verify.py`; add `--artifacts` to require the retained local binaries. `run-smoke.py` is the exact standalone workstation smoke driver; its build/cache paths and fresh work directory need adjustment for another installation. No binaries are committed.
