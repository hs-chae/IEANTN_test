# Evidence and scope

* The unconditional premise is exactly the supplied two-sided bracket
  with 112,129 on the closed range starting at exp(4096); no derivation
  of that premise or assumptions on smaller arguments are required.
  /papers/catalogue.json and /papers/FKS2-2206.12557v2.txt identify
  Fiori–Kadiri–Swidinsky (3), p. 2, and the definition of Li on p. 1;
  these are provenance only.
* For the conditional refinement only, /papers/Johnston2109.02249v2.txt,
  opening (1.1) and reference Sch76, supplies the cited statement of
  Schoenfeld Corollary 1 under full RH. We use the all-x conditional
  assertion from 2657 onward, not Johnston's finite numerical range.
  Only increments of li enter, avoiding normalization constants.
* Contributions here: mixed inverse-power decomposition yielding a
  sharp endpoint rule for two envelopes, explicit budget tests,
  RH integer transitions for the actual center, and a growing-error
  critical slope including a positive borderline example. Sharpness for
  independent envelopes does not establish necessity for primes.
  Reversing the tighter center limits and constructing a two-point
  perturbation repairs that issue for the RH integer tests. Neither
  the exact real optimal budget for primes nor unconditional necessity
  at the RH thresholds is established.

## Reproduction
In the assigned environment (Lean 4.34.0-rc2, Mathlib on existing path):
 
    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stability.lean
    /usr/bin/python3 check.py

Both checks passed. Stability.expand proves the polynomial identity;
Stability.endpoint is the non-strict endpoint comparison;
Stability.transfer gives the strict two-value implication for positive
scale and shift. Stability.benchmark combines these with the logarithmic
shift and exact rational arithmetic, universally quantifying the center
g and function f, with the supplied bracket on g as hypothesis in
common-denominator form. Substitute the prime count (extended by zero
on nonpositive inputs). Each printed axiom list for endpoint, transfer,
benchmark is [propext, Classical.choice, Quot.sound]. No external
calculation is consumed in the Lean proof.

check.py independently reads all ten table rows and uses exact rational
arithmetic and floor division on the defining H expression, including
negative cases. It is an ordinary computational cross-check, not
verified execution. Exploratory algebra and decimals are not proof
inputs. The analytic citations, sharpness examples, additional budgets
and growing-error arguments are mathematical proofs only.
