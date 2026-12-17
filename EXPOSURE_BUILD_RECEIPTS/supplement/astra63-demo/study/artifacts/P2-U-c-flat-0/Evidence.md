# Evidence and scope

* Primary input: the problem's strict real bracket with A=4096,
  coefficients 112 and 129, as granted, not rederived. No separate
  analytic input needed for the benchmark, table or endpoint method.
* Only the critical-scale asymptotic refinement additionally uses
  Fiori–Kadiri–Swidinsky, arXiv:2206.12557v2 (17 May 2023),
  /papers/FKS2-2206.12557v2.txt, (1), (3), (6), Corollary 22 (43)
  and its proof. The square root multiplies x, not divides: compare
  the relative normalization x/log x and exponent B=3/2. Reading
  flattened text as division would give an unjustified tighter bracket.
  No conditional estimate used.
* Contributions: positive-factor endpoint comparison, budget transfers,
  two-point upper tests, critical fifth-order error and borderline
  second-order classification. The separate large terms of H nearly
  cancel; low-precision subtraction is unreliable. Exploratory numerical
  estimates were replaced by exact rational comparisons. Failure of a
  sufficient lower test alone is not a counterexample; the upper tests
  reverse the bracket and use actual permitted functions. Exact optimal
  constants for the actual primes at this finite cutoff remain open here.

## Recheck

In the supplied environment (Lean 4.34.0-rc2 with Mathlib):

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stability.lean

Exit 0. For Stability.robust, Stability.benchmark and Stability.table,
the printed dependencies were each [propext, Classical.choice, Quot.sound].
This is a direct proof, not verification of an external program.
The generic symmetric theorem takes the bracket as a hypothesis;
the specialization uses Nat.primeCounting of the natural floor, real
logarithms, and functions on the reals only constrained on positive
arguments (extend arbitrarily elsewhere). check950 and table check all
six comparisons. Two redundant tactics after field_simp were removed
before successful checking. The sharpness constructions, asymmetric
version and fifth-order extension are paper proofs only. No formal
verification of analytic inputs is claimed.
