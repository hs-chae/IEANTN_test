# Scope and reproduction

* Proof.md is the standalone proof. The finite benchmark uses exactly the granted real-ray prime bracket, not a rederivation or any assumption about zeros. For the separate asymptotic result I used /papers/FKS2-2206.12557v2.txt, Fiori–Kadiri–Swidinsky, arXiv:2206.12557v2 (17 May 2023), pp. 1–2, definition of Li following (1) and unconditional (3) for all real arguments at least 2. Only its faster-than-log-power decay is needed there.
* New here: a nonnegative-coefficient endpoint test with affine deviations and variable starting point, its extremal interpretation, finite budget comparisons, and the eventual transition including the doubly cancelling boundary. No priority claim.
* Objections and repairs: substituting both error extremes at the same argument would be invalid; they are at distinct arguments, both on the closed ray. A sign test for a cleared numerator alone does not certify a positive margin; the cost includes the prescribed margin times the denominator. The granted bracket cannot identify the actual next asymptotic coefficient at critical slope, so the separate argument uses (3) directly. Endpoint failures for the relaxed class do not establish failures for primes. The optimal finite-ray prime budget is not determined.

## Checks run in /work

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean
    /usr/bin/python3 verify.py

Lean 4.34.0-rc2 with provided Mathlib; no local imports required. Final Lean run exited 0. Each of Stability.endpoint, transfer, robust, benchmark and checks (same namespace) printed only [propext, Classical.choice, Quot.sound]. The identity and monotonicity lemmas prove the endpoint implication; transfer uses strict scaled bounds, robust derives them from Bracket p and Budget p f d k, benchmark instantiates the rational comparison, checks proves all table intervals. Functions are real to real: extend functions on positive arguments by zero elsewhere; only the ray is used. For p equal to prime counting, Bracket p is exactly the supplied inequality after positive rescaling. The formalization takes that as hypothesis; necessity and the asymptotic extension are paper proofs only.

verify.py passed independently with Python integer and Fraction arithmetic, testing the seven intervals and the critical series by binomial transform and convolution through degree six at d=0,1,35/9. These checks are redundant, not a claim of verified Python execution. Exploratory polynomial expansions used offline SymPy; no such output is trusted by the Lean proof.
