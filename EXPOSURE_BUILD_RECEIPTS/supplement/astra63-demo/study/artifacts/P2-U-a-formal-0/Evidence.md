# Evidence and scope

* Input: the problem's unconditional two-sided strict bracket with 112,129 on the closed ray starting at exp(4096). Taken as given, not rederived. No prime estimate beyond it enters the benchmark or the numerical cutoff comparisons.
* For the additional asymptotic result only: /papers/FKS2-2206.12557v2.txt, arXiv:2206.12557v2 dated 17 May 2023, pp. 1–2 (Li definition and (3), all real x ≥ 2). Used as an unconditional theorem, not a numerical extrapolation. No zero hypothesis used. Catalogue consulted: /papers/catalogue.json.
* Contributions in Proof.md: exact worst-case two-point reduction for bands, sign certificate transferring a single endpoint test, explicit budget ranges with upper obstructions, and second-order critical-scale classification. Coefficient exploration used symbolic expansion and rational spot checks; neither is needed to trust the proof.
* Objections addressed: squaring a lower estimate that can turn negative would not justify an upper bound on the square; use nonnegativity and the upper estimate. A negative lower certificate alone does not disprove the prime case; separate opposite-bracket witnesses give the upper cutoffs. Exact largest budgets about the actual prime count remain undetermined. The critical-scale result is eventual, not an explicit starting point.

## Independent formal checks

From /work with supplied Mathlib environment (Lean 4.34.0-rc2):

    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean

Stability.lean is standalone Lean source. Stability.expand checks the polynomial identity, transfer the parameter lemma, endpoint the real log/shift and non-strict conclusion for general functions. Granted is a predicate on a real function P (instantiate with π extended by zero on nonpositive arguments); robust uses it with variable symmetric budget ≥212 and an endpoint test. benchmark proves the 950 case with 301034/1000000 from that predicate, not from a formalized prime number theorem. checks proves all 28 strict rational comparisons directly from D. During development a linear arithmetic step required distributing products and quotients over sums first; this is explicit in robust. Final build passed; #print axioms for endpoint, benchmark, checks reports only propext, Classical.choice, Quot.sound each. No native evaluation or external program verification is claimed. Necessity, strict refinements, counterexamples and asymptotics are ordinary mathematical proofs only.
