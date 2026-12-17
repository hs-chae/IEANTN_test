# Evidence and scope

* Input used as granted, not rederived: for every real y ≥ exp(4096), the strict lower and upper bounds S(y)+a y/(log y)^6 for π(y) with a respectively 112 and 129 (problem statement; attribution to Fiori–Kadiri–Swidinsky (3) is from that statement). No paper version or endpoint extrapolation is substituted for this input.
* For the final asymptotic consequence only: /papers/Axler2207.02486v2.txt (PDF counterpart same stem), p. 1, (1.4) for every positive integer n, specialized to n=7: the factorial expansion through 6! with remainder O(x/log^8 x), unconditional. Neither RH nor a separate explicit prime bound is used.
* Context consulted: /network/GUIDE.md, Prime counts, and /papers/DudekPlatt1407.1901v1.txt §2.1 (leading cancellation). No reliance on their explicit criteria. The sign issue flagged in the guide matters at m=-838: truncating a positive multiplier from below does not bound a negative product from below. The proof instead keeps the multiplier exactly. Squaring a one-sided upper estimate without controlling the other sign would also be unsafe; f is nonnegative.
* Contributions here: exact split in the two reciprocal logs giving endpoint monotonicity for asymmetric affine allowances; sharpness for variable centres, finite budget tests and two-point obstructions even with centre fixed; critical affine budget including the doubly cancelling case. No priority claim.

## Reproduction

In the supplied environment (Lean 4.34.0-rc2, preconfigured Mathlib):
    
    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean
    /usr/bin/python3 test.py

Stability.lean checks the exact identity, monotonicity and transfer from direct envelopes with i=-206-m, L=-F; budget derives the envelopes from the granted bracket for an arbitrary centre g and symmetric constant error r ≥ 318. P uses the common denominator s^6, so y P(0,log y) is S(y) by distribution for log y > 0. Extend functions arbitrarily by zero off the positive axis. benchmark proves the strict nine-decimal bound under Bracket g, not an axiom about primes. The three printed dependencies for each of transfer, budget and benchmark are propext, Classical.choice, Quot.sound. No native evaluation is needed.

test.py uses exact integers and Fraction, with // rounding toward negative infinity. direct clears the denominators of the two endpoint terms with k=n+1; expanded uses the split identity independently. It checks the five floors printed in Proof.md and sample identities and monotonicity with zero and nonzero slopes. This is a reproducible arithmetic cross-check, not source verification or a sampling argument for the continuum.

The sharpness constructions, other budget examples and asymptotics are paper proofs, not formalized. The exact largest integer budgets for π remain undetermined within [1087,1104] for the target and [1360,1377] for uniform positivity. The asymptotic result gives no explicit onset.
