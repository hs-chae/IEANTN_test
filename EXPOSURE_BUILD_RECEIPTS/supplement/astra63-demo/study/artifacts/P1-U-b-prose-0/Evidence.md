# Evidence and scope

* Sole non-elementary input: the question's unconditional open bracket for all real arguments from exp(3400), with normalized sixth-order coefficients -166 and 406. No assumptions about zeros are used. Checked the attribution against /papers/catalogue.json and /papers/FKS2-2206.12557v2.txt (arXiv:2206.12557v2, 17 May 2023, introduction (1), (3)): (3) is the 9.2211 square-root-log exponential error bound against the integral from 2 for x ≥ 2. It is not itself the bracket. No independent derivation or reliance on other claims in that paper.
* New here: positive-coefficient transformation of the exact two-point worst-case expression, parameter test and bracket-only sharpness, affine budget extension and exact worst liminf for bounded variable fifth-order budgets. Rounding the two leading terms before subtraction risks severe cancellation. Exact arithmetic also matters at 625: rounding to 0.200 would give an invalid certificate. Monotonicity is used on a polynomial test with nonnegative target, not asserted for an arbitrary signed comparison. No inference of failure for actual primes from failed tests. Disjoint pairs repair the possible conflict of signs in constructing adverse errors along a sequence.
* /work/Stability.lean (Lean 4.34.0-rc2, installed Mathlib) proves the fixed-budget transfer including the log shift, strict inequalities, endpoint polynomial identity and comparison, numerical tests and benchmark. Bracket P is the supplied input as a hypothesis for a general reference P. S is definitionally written using H, equal to the stated sum by common denominator on the domain. Extend functions by zero at nonpositive arguments to use the real-function signatures. No claim to formalize prime counting or prove the supplied input. The sharpness construction, affine and asymptotic extensions are paper proofs only. Optimal budgets for the specific prime counting function remain undetermined.
* Reproduce in the assigned environment:

      cd /work
      export LEAN_PATH=/work:$LEAN_PATH
      lean -j2 Stability.lean
      /usr/bin/python3 check.py

  Lean exited 0; #print axioms for endpoint, test, stable, benchmark, tests gave only propext, Classical.choice, Quot.sound. No evaluation oracle. gen.py just emits the definition prefix of the checked source and is unnecessary to build. No source-to-formal verification of Python is claimed.
* check.py independently evaluates the original rational comparison via integer powers and exact fractions, using floor division after scaling by one million. Its affine function corrects the smaller argument budget by k. Output (first column is b, then for the last three rows 100 times the fifth-order coefficient with b=0):

      550 266182
      624 200856
      625 199973
      851 463
      852 -419
      24 31220
      25 1199
      26 -28822
