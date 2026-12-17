# Evidence and scope

- Proof.md contains the standalone argument. The sole prime input for the
  finite result is the assigned strict real bracket with coefficients
  -166 and 406 from exp(3400) inclusive. It is taken as granted, not
  rederived. For the growing-budget result the fixed bracket would not
  resolve the cancellations. I used /papers/FKS2-2206.12557v2.txt
  (edition identified via /papers/catalogue.json; corresponding PDF
  FKS2-2206.12557v2.pdf), introduction (1) Li definition and (3),
  x >= 2, as quoted in Proof.md. No RH or finite zero verification
  premise is added. DudekPlatt1407.1901v1.txt section 2.1 was consulted
  for context on the classical expansion, not used as a theorem.
- Contributions here: exact endpoint comparison by separating the two
  reciprocal variables, budget tests and sharpness for box data,
  and the critical affine budget classification. An asymptotic leading
  term alone does not control the finite endpoint. In particular a
  negative shifted error cannot just be evaluated with 1/t instead of
  1/(t-1); the D polynomial retains all the extra loss. Extremizers
  for box data need not correspond to primes. The optimal finite
  budget for the actual prime centre remains undetermined.
- Reproduce in the supplied offline environment:
  ~~~
  cd /work
  LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean
  /usr/bin/python3 test.py
  ~~~
  Both passed. Lean 4.34.0-rc2 with Mathlib: decreasing (score
  nondecreasing in cutoff), identity, endpoint, transfer, benchmark
  each printed only propext, Classical.choice, Quot.sound. Benchmark
  proves 26618/100000 < Y for arbitrary real functions p,f under
  the strict bracket and nonnegative budget hypotheses; instantiate
  p with real pi-count. Model y t u is S(y)+u E(y) at t=log y
  by factorial evaluation and distributivity. No formal prime
  estimate, sharpness construction or asymptotic proof is claimed.
- test.py uses exact integer and rational operations (floats only for
  display), compares the endpoint polynomial with direct substitution,
  checks table inequalities by assertions and independently sums the
  expansion coefficients at zero and double cancellation. Run without
  assertion suppression. These are reproducible arithmetic checks,
  not source verification; the mathematical formulas and Lean result
  do not depend on trusting Python execution.
