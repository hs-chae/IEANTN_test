# Evidence and scope

Input trusted as stated in the question, for every real x from exp(3400)
inclusive: S x − 166 x/log(x)^6 < π(x) < S x + 406 x/log(x)^6.
This is exactly Stability.bracket with center π (S expanded through 4!).
The attribution to Fiori–Kadiri–Swidinsky arXiv:2206.12557v2 (3)
is provenance supplied with the problem, not an assertion that (3)
itself is the bracket. No rederivation or independent validation of
that input, other paper reliance, or RH step. No estimates below the
cutoff are needed.

## Reproduction

In the supplied offline environment (Lean 4.34.0-rc2, Mathlib):

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean

Checked successfully, exit 0. All four printed declarations (tests,
transfer, robust, benchmark) report only
[propext, Classical.choice, Quot.sound].

* shifted and identity verify the exact cancellations. mono proves the
  full ray inequality, not a grid test. transfer takes arbitrary normalized
  values a,b with strict shifted lower estimate and nonnegative b bounded
  above. It allows changed L,U and starting log T.
* normalize, robust and benchmark cover the passage from a raw strict
  bracket for any real center g with the given constants, and absolute
  budget b, to the original Y and the specific strict 26618/100000
  conclusion at b=550. Real functions can be extended arbitrarily on
  nonpositive arguments. Instantiation with prime counting uses the
  granted hypothesis externally.
* tests verifies the exact benchmark fraction, the two pairs of budget
  comparisons and the mixed-error endpoint comparison by rational
  arithmetic. The interval conclusions use the mathematical transfer,
  not a numerical extrapolation. Exploratory symbolic expansions and
  rational spot checks are superseded by these proofs. No source-program
  verification claim.

## Contributions and limits

The two-variable polynomial remainder makes endpoint minimization exact
despite cancellation through the cubic. A leading asymptotic estimate
alone would not control the left endpoint. In particular using t instead
of t−1 for the shifted error would undercharge it; the identity keeps
all powers of 1/(t−1). Nonnegativity is used before squaring. The
formal normalization required distributing the budget sum explicitly
and matching the order instances before clearing denominators.

Proof.md additionally gives the weak-envelope version, sharpness for
independent envelopes, and the critical fifth-power perturbation law
with a single function witnessing necessity; these generalizations are
paper proofs, not formalized beyond the indicated checks. Thresholds
624 and 851 concern what can be guaranteed for arbitrary centers in
the bracket. The best finite budget for actual primes is not determined.
At d=1/3 the limiting argument rules out a uniform positive margin,
not eventual strict positivity without such a margin.
