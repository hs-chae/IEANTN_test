# Scope and reproduction

* Proof.md is the mathematical argument. The exact premise used for the finite benchmark is the supplied unconditional 112,129 bracket at log ≥4096 (not rederived). No RH or computational prime tables needed.
* Local editions identified via /papers/catalogue.json. /papers/FKS2-2206.12557v2.txt pp. 1–2 (1),(3) gives the normalization with integral from 2 and the absolute error for all real x ≥2 used for the asymptotic extension. Only that theorem statement is imported for this part; no audit of the underlying numerics. /papers/DudekPlatt1407.1901v1.txt §2.1 and Lemma 2.1 for precedent on the leading cancellation and transfer from two coefficients; no reliance on their remainder inequalities.
* Contributions here: parameterized exact two-reciprocal losses, endpoint optimality for inclusive bands under the stated conditions, certified benchmark, sensitivity in both directions, and the affine-budget classification including the twice-cancelled boundary. No claim of literature priority.
* Pitfalls: using a positive-series truncation under the negative shifted coefficient can reverse the desired inequality. Expansion in 1/(t−1) keeps that loss exact. Squaring requires nonnegativity only at x. Extremizers for coarse bands need not be admissible around π; the reverse test instead uses a genuine perturbation. The exact largest constant budget for the fixed π target is not determined (1080 works; 1110 fails). The affine result is eventual, without a numerical onset.

Run in the assigned environment (Lean 4.34.0-rc2, supplied Mathlib):
```
cd /work
export LEAN_PATH="/work:$LEAN_PATH"
lean -j2 Stability.lean
/usr/bin/python3 test.py
```
Both completed successfully. Stability.lean checks the real algebraic identity exactB, monotonicity monoB, strict two-point theorem transfer, symmetric parameter theorem robust (r ≥318), and benchmark with conclusion 3/10 < Y. The center g is arbitrary subject to Input, so specialize to the real-valued count on positive arguments (extend by zero elsewhere); H is the divided bracket with factorials written out. The hypotheses use nonnegativity at the tested point only. Each of transfer, robust, benchmark printed only propext, Classical.choice, Quot.sound. The input is a hypothesis, not a Lean axiom. Other consequences including optimality, reverse example and asymptotics are paper proofs, not claimed formalized.

test.py is an independent arithmetic cross-check only. Python integer and Fraction operations use exact rationals; enumerate starts at 1 to implement the displayed coefficient convention. For each tested pair it checks equality with direct substitution at T and the stated rational threshold; the reverse test also checks the linear-only comparison. Approximate displays for 950,1080,1350 and reverse were respectively 0.30103460, 0.20578099, 0.00794657, 0.19625563. No proof relies on float rounding or on execution of this script; no source-to-formal program verification claimed.
