# Scope and reproducibility

* Input for the finite result: the question's unconditional real bracket
  S(y) - 166 y/log^6 y < π(y) < S(y) + 406 y/log^6 y for
  y ≥ exp(3400), inclusive. It is used as granted, not reconstructed.
* For the further asymptotic result only: /papers/catalogue.json,
  /papers/FKS2-2206.12557v2.txt, Fiori–Kadiri–Swidinsky,
  arXiv:2206.12557v2, definition around (1) p. 1 and inequality (3)
  p. 2 for x ≥ 2. Only decay faster than every inverse log power
  relative to x is required. No RH or zero verification added.
* /network/GUIDE.md, Prime counts, provided context on sign and
  truncation; no criterion from it is assumed.

Proof.md gives an exact two-variable loss decomposition, a parameterized
endpoint theorem with envelope sharpness, budget tests, and an eventual
critical-slope/intercept classification for actual primes. These are
derivations here, not claims of priority. A negative sixth coefficient
cannot just be carried unchanged when shifting the denominator: the
exact expansion retains its entire multiplier. Also, increasing the
constant budget to 625 misses the target by the envelope test; the
failure example applies only to bracket information. The actual optimal
finite budget for primes is not determined. No continuity of perturbations
is used, and the asymptotic obstruction uses disjoint evaluation pairs.

Run in the assigned environment:

    cd /work
    /usr/bin/python3 test.py
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean

Both exited 0. The Python test is independent exact rational arithmetic
on H (integer powers and Fraction division, checking both strict
bounds for all six scaled floors). It is not a verified program or a
dependency of the proof. Lean 4.34.0-rc2 with Mathlib checks the real
affine theorem robust (k = -206-b; argument order of H is t,k,a,c),
primeTransfer for any bracketed p and d ≥ 40, benchmark at 550, and
thresholds for the adjacent integers and affine example. All four
#print axioms reported only [propext, Classical.choice, Quot.sound].
The bracket and error are hypotheses, not new axioms; functions on
positive arguments can be extended arbitrarily elsewhere. S uses the
equivalent common denominator P(log x)/log^6 x multiplied by x.
Envelope attainability, instantiation of the arithmetic input, and
the further asymptotic result are mathematical proofs, not formalized.
