# Scope and reproduction

The only analytic input for the benchmark is the problem's granted strict
two-sided S bracket (166 below, 406 above, from log 3400 inclusive).
No derivation of that input is required or claimed. For the additional
affine-budget result only, I checked /papers/FKS2-2206.12557v2.txt,
definition (1), display (3) and Corollary 22 (43): unconditional for
x >= 2, integral starting at 2; (3) rounds the decay rate down.
No conditional estimates or optional network materials used.

From /work with supplied Mathlib (Lean 4.34.0-rc2):

    lean -j2 Stability.lean
    /usr/bin/python3 test.py

Both passed. Stability.robust proves the new asymmetric transfer
theorem via expansion and transfer (nonnegative loss coefficients)
and comparison (one-sided substitutions). Stability.benchmark and
Stability.increased specialize to floor then Nat.primeCounting, with the
granted bracket as an explicit premise. Each of these three top-level
results prints only propext, Classical.choice, Quot.sound. Functions
are extended to all reals arbitrarily outside the positive domain.
The independent Python checks use exact integers and Fraction for
the table, and convolution on a determining 3 by 3 grid for the affine
coefficients. Initial expansion errors were corrected: the linear-in-c
contribution at degree five is -5c-2c and the c squared term first
enters at degree eight. No verification of Python execution is claimed.

Bracket sharpness and the eventual affine classification are mathematical
proofs only. The two-point extremizers require no compatibility at
neighboring points. Bracket sharpness does not decide the optimal
finite budget for the actual prime function; the affine result gives
no numerical onset.
