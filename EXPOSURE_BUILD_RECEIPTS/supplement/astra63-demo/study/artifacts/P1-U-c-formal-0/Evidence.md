# Evidence and scope

* Only arithmetic input about primes: the supplied unconditional strict bracket for every real x ≥ exp(3400), coefficients −166 and 406 with scale x/log⁶ x. It is used directly, **not** independently derived here. Its supplied provenance is Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2 (3); /papers/catalogue.json lists FKS2-2206.12557v2.pdf. No paper text, optional network statements, prime tables, or zero checks needed.
* Proof.md gives the transfer formula, bracket sharpness, budget tests and limiting minimax result. The key device is to divide the shifted expression in t−1 rather than estimate a Taylor tail. The pure polynomial parts then differ by exactly one. The coefficient test would fail at a=166 (negative coefficient in D); enlarge small radii to 40 if needed. An endpoint calculation alone would not control the continuum; nonnegative coefficients do that here. Squaring requires the nonnegative hypothesis. The abstract sharpness example must stay strictly inside the bracket elsewhere, even if b=c=0; the clipped midpoint handles this. Nothing here establishes failure for actual primes at radius 625.
* Stability.lean imports Mathlib and works directly over the reals. Extend the functions arbitrarily to nonpositive arguments. Input is precisely the granted hypothesis on a real-valued center p (instantiate with prime counting); Budget is the pointwise absolute error. The err definition uses reciprocal powers, equivalent by field arithmetic. In namespace Stability, leftId/rightId are the exact weighted expansions, mono the coefficient comparison, transfer the strict general theorem, robust the two-budget specialization, benchmark the 266182/1000000 result, enlarged and mixed the two further fifth guarantees. No oracle for the prime bracket is defined: it is an explicit argument. Closed brackets, sharpness and the limiting result are proved on paper only.
* Reproduce in the supplied environment, keeping the preconfigured Mathlib search path:

```sh
cd /work
export LEAN_PATH="/work:$LEAN_PATH"
lean --version
lean -j2 Stability.lean
/usr/bin/python3 check.py
```

Lean 4.34.0-rc2. Each of the five printed theorems reports only propext, Classical.choice, Quot.sound. Numerical goals use norm_num with proof terms. check.py separately uses exact rational arithmetic (Fraction, no floats; run with assertions enabled). It compares both formulas at t=3401, 3401.5 and 10^9 for all four rows, checks the decimal intervals at 3401 and strict ordering toward the limiting bound, and prints endpoint fractions. These tests are illustrative, not a claim of source verification or a substitute for universal proofs.
