# Evidence and scope

- Proof.md is the standalone proof. For the finite estimates the only prime input
  is the assigned unconditional statement (strict 112,129 bracket, all real
  arguments from exp(4096) inclusive). It is not rederived. Multiplying the
  assigned S by log(y)^6/y gives P with constant term zero.
- For the additional eventual result I used /papers/FKS2-2206.12557v2.txt,
  Fiori–Kadiri–Swidinsky, arXiv:2206.12557v2 p. 2 (3), including the
  integral convention there. The only needed consequence is an error
  o(y/log(y)^8). Neither RH nor any optional statement collection is used.
- Contributions here: the two-parameter endpoint rule, interval sharpness,
  explicit budget tests and the two-term transition with double cancellation.

## Reproduce

From the assigned environment (Lean 4.34.0-rc2 with Mathlib):

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stable.lean
    /usr/bin/python3 check.py

Both passed. In Stable.lean, endpoint uses the equivalent factorization
1-D = W(s) Q(-200-L,U-129,1/s) with Q coefficientwise nonnegative.
For W decreasing it clears denominators and expands the difference
with A=5+a, s=A+b for nonnegative a,b. transfer proves the real-function
statement; robust widens the reference bracket via absolute errors;
benchmark and resilient specialize it. tableCheck proves all five rational
enclosures. Each of those six printed axiom lists was exactly
[propext, Classical.choice, Quot.sound]. The input is a hypothesis Bracket g,
not a new axiom; prime counting itself is not formalized.
The sharpness and asymptotic arguments are written proofs only.

check.py independently evaluates the original endpoint expression over
exact integers and fractions and checks the series convolution on an affine
basis and the critical pair. This suffices for the displayed coefficients
since two modified factors cannot occur in a product of index sum at most
6. It returned the critical list with six zeros and 968/9. This script is
supplementary, not source-verified or needed for the proof.

## Limitations and repairs

Squaring a lower approximation can be invalid when negative; only the
positive upper majorant is squared. Coefficient negativity need not persist
for very small budgets; inclusion in a larger error class avoids requiring
it there. The 1088 and 1361 tests do not refute guarantees for actual primes:
opposite reference extremes are only an interval model. The optimal constant
and exact finite budget cutoffs for actual primes remain undetermined.
