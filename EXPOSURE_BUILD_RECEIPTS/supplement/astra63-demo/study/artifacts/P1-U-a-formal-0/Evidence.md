# Scope and reproduction

* Sole number-theoretic input: the question's strict two-sided bracket at log ≥ 3400, including equality at the cutoff in the domain. B is exactly S plus the indicated sixth-order term. Checked attribution against /papers/FKS2-2206.12557v2.txt (PDF of same stem, Fiori, Kadiri, Swidinsky, Sharper bounds for the error term in the prime number theorem, v2, p. 2, (3), all x ≥ 2). That display estimates the Li error; the integrated bracket is granted separately, not quoted as the display itself. No independent verification of its derivation or reliance on conditional estimates.
* Proof.md gives the new endpoint certificate, robustness bounds, bracket-only optimality test and asymptotic threshold. A single numerical endpoint test without propagation would leave all larger reals open. The reciprocal-variable polynomial proves propagation even with linearly growing budgets. Squaring would fail for unrestricted negative f; only the nonnegative upper comparison is squared. The growing-budget test overestimates the earlier error by r; no claim of fixed-cutoff optimality for r > 0.
* Run in the supplied environment:

```sh
cd /work
export LEAN_PATH="/work:$LEAN_PATH"
lean -j2 Stability.lean
```

Lean 4.34.0-rc2 with Mathlib. Stability.cert proves the polynomial identity with v = D/s and h terms grouped; mono and test propagate it. pair, reduce and robust give the functional result. benchmark and growing specialize it. table checks all ten strict rational inequalities. Each printed dependency list contains only propext, Classical.choice and Quot.sound. Direct proofs, no native arithmetic oracle. Exploratory rational checks are superseded by table.

The reference p is arbitrary subject to Bracket; instantiate with the prime count by the granted input, restricting to the required tail. Real functions may be extended by zero off the positive axis. The grant is a hypothesis, not formalized prime theory. Sharpness and asymptotic necessity are paper proofs only. Exact finite-cutoff optimality for the true prime count remains undetermined.
