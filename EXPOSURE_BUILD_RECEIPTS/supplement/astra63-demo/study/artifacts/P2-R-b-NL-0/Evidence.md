# Evidence and scope

Input used as a theorem: the problem's strict two-sided bracket with log
threshold 4096, coefficients 112 and 129, for all real inputs. In the notation
of Proof.md, S(x)+a x/(log x)^6 = x P_a(log x) by expanding the five
factorials. The stated provenance is Fiori–Kadiri–Swidinsky (3), arXiv
2206.12557v2. Checked the catalogue and opening of
/papers/FKS2-2206.12557v2.txt for identification only. Neither the
integration-by-parts deduction nor the underlying PNT computations are
reverified here. No other prime estimate and no RH.

Contributions here: exact endpoint certificate by decomposition into two
reciprocal polynomials, matching infimum for the relaxed band, integer
budget tests and actual two-point failure witnesses, and a critical-slope
extension including a decaying positive margin. No novelty priority claimed.

Checks from /work:

    LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean
    /usr/bin/python3 check.py

Both passed (Lean 4.34.0-rc2). Stability.identity proves exact cancellation,
mono proves endpoint comparison, transfer handles arbitrary normalized data,
band accepts variable constant budget B >= 318, benchmark checks the exact
rational margin, and original proves the benchmark in x with exp 1 for e,
for any real-valued reference p satisfying the granted bracket, so instantiate
with prime counting extended arbitrarily off positive inputs. Both printed
axiom lists (transfer and original) are [propext, Classical.choice, Quot.sound].
The formalization starts at the bracket. In development a conversion tactic
in the scaling step failed; explicit transitivity with a ring equality fixed
it. The final code needs no admissions.

check.py uses exact integer and Fraction arithmetic. It checks open intervals
in units of 1/100000 against the endpoint formula, independently evaluates
the unexpanded difference at both band extremes for each row and four log
inputs (including a half-integer), and spot checks the critical cases.
These are reproducibility tests, not verified execution or a continuum proof.
Extensions beyond the formal lemmas are proved on paper.

Cautions: squaring an upper comparison needs sign control, supplied by
nonnegativity. Plugging the lower certificate into a failed threshold test
does not disprove a guarantee for actual primes; the reverse comparison
costs 17 budget units. Exact optimal actual-prime budgets within the resulting
gaps are not determined. For varying budgets the fixed-coefficient monotonicity
argument alone does not apply; the critical case uses pointwise substitution
with different budgets at the two arguments.
