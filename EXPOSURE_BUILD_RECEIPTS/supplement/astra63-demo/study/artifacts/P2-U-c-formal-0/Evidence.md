# Evidence and scope

The sole analytic input about primes is the granted strict bracket for
all real log x ≥ 4096, coefficients 112 and 129, exactly as stated in
the problem. It is taken as a theorem, not reconstructed by quadrature
or deduced formally from a published estimate. For provenance I checked
/papers/catalogue.json and /papers/FKS2-2206.12557v2.txt (corresponding
PDF /papers/FKS2-2206.12557v2.pdf), Fiori–Kadiri–Swidinsky v2,
17 May 2023, pp. 1–2: Li integrates from 2, and (3) is the bound
9.2211 x sqrt(log x) exp(-0.8476 sqrt(log x)) for the absolute
prime counting error against Li for x ≥ 2. No reliance on conditional
results, other versions, or the optional network.

Contributions here: exact loss polynomials in two reciprocals, endpoint
transfer for asymmetric envelopes, rational budget tests and sharpness
in the bracket model, and the critical fifth-power error with explicit
tail and matching sparse obstruction. See Proof.md. Simply squaring
bounds without nonnegativity could fail; the transfer only needs
nonnegativity at the unshifted argument. The shifted bound cannot be
used below the given cutoff. The loss argument would not automatically
be monotone for small L; weakening the lower coefficient to -206
repairs this. An endpoint obstruction using artificial centers would
not refute a claim about primes; the critical-scale obstruction instead
perturbs the actual center. The exact maximal fixed budget for actual
primes at this cutoff is not determined.

## Reproduction

In the supplied environment (Lean 4.34.0-rc2, commit
6a10ac8c22beadecabdbb0919c2b50214762f91d, preinstalled Mathlib):

    cd /work
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean
    /usr/bin/python3 tests.py

Both succeeded. Stability.lean imports Mathlib for real arithmetic,
exp/log laws, order and tactics. In namespace Stability:
identity and endpoint prove the decomposition and comparison for
c=0; transfer proves the strict version from W envelopes;
budget for B ≥ 318 and benchmark take the bracket as a hypothesis on
an arbitrary real function p. Substitute the prime count (arbitrarily
extended outside positive inputs); W is exactly the expanded bracket
since H has factorial coefficients. The conclusion at an arbitrary x
uses only 0 ≤ f x, hence applies under global nonnegativity. mixed_id
and mixed_endpoint prove the variable-coefficient D comparison;
substituting L+c(t-1), U+ct into D gives the mixed D of the proof.
All five printed axiom lists (endpoint, transfer, budget, benchmark,
mixed_endpoint) were exactly propext, Classical.choice, Quot.sound.
No custom axioms or native decision procedure. The full mixed transfer,
sharpness examples and critical-limit arguments are paper proofs.

tests.py is supplementary exact arithmetic, not a verified program:
Python integers and fractions.Fraction implement rational operations,
with positive denominators throughout. H evaluates the stated polynomial
and D evaluates the unsimplified shifted difference. Assertions check
the five open table intervals, the extra mixed test B=950, c=1/10
(863 < one million times D < 864), and the proposed tail bound at
B=950 for c=1/4, 33/100 and 333333/1000000. No sampled test is used
to infer monotonicity or a uniform claim.
