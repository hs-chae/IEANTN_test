# Evidence and scope

* Proof.md gives the mathematics. The sole prime input for the finite threshold result is the task's granted strict bracket with 112 and 129, for every real argument at least exp(4096). It is not re-certified.
* For the asymptotic extension only: /papers/catalogue.json identifies /papers/FKS2-2206.12557v2.txt (Fiori–Kadiri–Swidinsky, 17 May 2023). See p. 1 for the integral convention and p. 2 equation (3), Corollary 22, for the unconditional bound for all x ≥ 2. Only super-polynomial decay in log x is needed. No zero hypothesis is imposed.
* /network/GUIDE.md, Prime counts, provided background on the square expansion and sign hazard; no criterion from there is invoked. A positive shifted-factor truncation applied indiscriminately to a negative error coefficient can reverse the required inequality. The proof instead separates that term, bounding the factor from above, and uses an exact positive remainder for the rest. Squaring requires nonnegativity at the upper argument. No extrapolation below the input threshold is used.
* Contributions here: two-point transfer with independently variable coefficients, explicit budget versus margin, formal verification through the real-variable rescalings, and the asymptotic worst-case transition including double cancellation. The finite bounds are sufficient, not asserted optimal. The double cancellation cannot be decided merely by substituting the two different constants of the supplied bracket into the same endpoint estimate; the refinement uses the cited theorem.

## Reproduction

In the supplied environment (Lean 4.34.0-rc2 with Mathlib):

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stability.lean

Exit 0. Each printed axiom list for Stability.transfer, robust, benchmark, test1086 and test1359 was [propext, Classical.choice, Quot.sound]. No extra computation oracle. The source proves the normalized transfer and the full budget implication for arbitrary real-valued p satisfying Bracket p, not a formal derivation of Bracket for primes. Instantiate p with the prime count extended by zero on nonpositives, and extend f there by zero. The named tests are universal proofs, respectively 950 → 3/10, 1086 → 1/5, 1359 → 1/2000; the domain includes equality. The asymptotic extension is proved on paper only. No effective onset for that extension or exact largest finite-domain budget is claimed.
