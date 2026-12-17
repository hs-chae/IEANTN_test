# Evidence and scope

## Inputs

The exact analytic input used is the **granted statement in the question**:
for real x >= exp(3400), S(x)-166x/log(x)^6 < pi(x) <
S(x)+406x/log(x)^6. Its stated provenance is Fiori–Kadiri–Swidinsky
arXiv:2206.12557v2 (3) plus integration by parts. No separate inference
from that paper is required or claimed; I have not reverified that
derivation. No other prime estimates, conditional hypotheses, network
lemmas or computations of primes enter.

## Contributions

Proof.md gives the two-point envelope, coefficient sign proof of the
endpoint test for a two-parameter budget, bracket-only optimality,
neighboring integer threshold tests, and a critical slope result with
an extremizing sequence for pi itself.

Stability.lean proves the real-function result for constant budget B <= 624
and target 1/5 from the input bracket. In namespace Stability:

* P and S use the factored factorial polynomial. Bracket and Budget
  represent exactly the input inequalities, the latter with parameter B.
  Real functions may be extended arbitrarily off the positive reals.
* envelope combines the errors. loss is the negative of the nonconstant
  part of 5(1+w)^6(H-1/5) at B=624,c=0. endpoint proves loss < 4;
  core checks the identity after clearing denominators and uses this
  strict estimate.
* robust performs the shift, sign-sensitive squaring, scaling and
  endpoint application. benchmark specializes to 550 with piR defined
  by natural prime counting at floor x. The bracket is an explicit
  hypothesis, not an added axiom.

## Reproduction

In the supplied environment (Lean 4.34.0-rc2, Mathlib on LEAN_PATH):

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean
    python3 check.py

Lean exited successfully. Both #print axioms reports (Stability.robust
and Stability.benchmark) list only propext, Classical.choice, Quot.sound.
No native evaluation is required.

check.py ran successfully with assertions enabled. It uses Python integer
and Fraction arithmetic (no rounded logs or exponentials), tests the
five strict enclosures in Proof.md, verifies D after multiplication by
w^4 at 17 distinct integers (both sides degree <= 16, so sufficient),
and checks the 12 coefficient comparisons. It also prints the nonconstant
coefficients before multiplication by -5 for the Lean loss polynomial.
This is an independent arithmetic check, not source verification; Lean
proves its specialized polynomial identity directly without trusting
the script. General parameters, sharpness and asymptotics are proved
on paper only.

## Objections and limits

Merely testing the starting point would leave the continuum uncontrolled;
the sign argument is for a *cleared* difference, not a numerical
monotonicity assumption. Using a smooth or correlated error at the two
arguments would not cover arbitrary functions; the proof allows independent
extremes and clips negative choices in the sharpness construction.
The failures at budgets 625 (target 1/5) and 852 (positivity) are for
the abstract bracket class. The exact finite-start optimal budget for
the actual prime counter is not determined.
