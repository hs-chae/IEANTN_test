# Scope and reproduction

- Input: the supplied strict real-variable bracket at and above exp(3400),
  with sixth-order coefficients -166 and 406. It is the explicit premise
  `input` in Stability.benchmark. No derivation from the underlying paper
  is claimed. Catalogue /papers/catalogue.json lists the attributed version
  as FKS2-2206.12557v2.pdf (equation (3) per problem); no paper theorem
  is independently invoked. No RH input or numerical prime data.
- Proof.md gives the mathematics. New here: exact separation into two
  loss polynomials with a coefficient sign criterion, the budget transfer,
  benchmark and sharp bracket-only sensitivity, and the critical fifth-power
  error scale with a simultaneous adverse example.
- Objections addressed: discarding the shifted Taylor tail without regard
  to the negative sixth coefficient could reverse a bound; the identities
  keep that term exact. The coefficient test need not hold for small
  budgets; enlargement repairs this. A negative envelope guarantee cannot
  disprove stability for primes; envelope optimality uses arbitrary reference
  functions, whereas fifth-power necessity uses actual primes.

From /work in the supplied environment (Lean 4.34.0-rc2):

    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stability.lean
    /usr/bin/python3 test.py

Stability.lean imports Mathlib. In namespace Stability, algebra proves the
combined identity, mono the uniform comparison, transfer the result for
two local envelopes, budget the symmetric constant-budget corollary.
benchmark specializes to the granted input (primeCounting of the natural
floor, counting primes through that integer) and proves the strict rational
margin 266182/1000000 including the endpoint. Restrict total real functions
to positive arguments or extend by zero in the reverse direction.
sensitivity checks the four comparisons straddling the two cutoffs.
Build succeeded; #print axioms for budget, benchmark and sensitivity
each gave [propext, Classical.choice, Quot.sound]. No native evaluation.
Variable budgets, infimum arguments and the critical scale are paper proofs,
not formalized. Optimal constant budgets for actual primes are not determined.

test.py is a redundant exact arithmetic test, not verified source. For
integer inputs t>1 and a=D,b=B it uses Python rational arithmetic, expands
L via the binomial, asserts equality against the normalized two endpoint
values raised to the indicated powers, then prints budget, exact bound
and floor of a million times the bound (including negative floors).
Observed floors in order for 550,624,625,626,850,851,852:
266182,200856,199973,199090,1346,463,-419.
The proof includes a direct integer alternative; no program output is
needed as an assumption.
