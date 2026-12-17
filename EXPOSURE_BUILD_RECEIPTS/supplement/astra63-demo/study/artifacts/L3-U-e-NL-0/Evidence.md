# Verification of deliver

Complete, unconditional. The only new source is /work/Answer.lean (SHA-256
9906e4144adf8aeb447c5771394227a0e372245102f2f2831927f4f539f2cd19).
The theorem statement is as assigned. A local maxHeartbeats setting affects
elaboration of deliver. No supplementary library, paper, external code,
or modification of dependencies was used. The proof and all helper lemmas
were written for this task. Imports from the assigned prebuilt Mathlib:
Mathlib.NumberTheory.Chebyshev, Mathlib.NumberTheory.ArithmeticFunction.Misc,
Mathlib.Tactic. No local imports. I inspected the offline Lean environment
by listing declaration names and using #check; temporary probes were removed.

## Rebuild

In the assigned Lean 4.34.0-rc2 environment, starting without any project
build products and using the provided offline dependencies:

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean --version
    lean -o Answer.olean Answer.lean

The final build exited 0. Output of the included #print axioms deliver:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

## Derivation and proof engineering

Write L = lcmUpto n, P and Q for the two prime products, D(x) = sigma(1,x)/x.
All six primes are above sqrt(n) and below n, so Nat.factorization_lcmUpto
and Nat.log_eq_of_pow_le_of_lt_pow give exponent one. They exceed two:
if p(0) = 2 then n < 4, impossible by the ordering.

Split off exact prime powers via Nat.ordProj_mul_ordCompl_eq_self and prove
coprimality by factorization addition. Apply isMultiplicative_sigma and
sigma_one_apply_prime_pow. Removing the three q's gives L = Qy and
D(L) = C D(y), C the product of 1+1/q. Doubling each p exponent from
one to two multiplies D by the corresponding gain 1+1/(p(p+1)).
The intervening operations preserve exponents at other primes (elsewhere,
unchanged). For t = 2^log₂(n) with integer floor log, y has exact 2-part t.
Replacing t by 4t increases the local factor from (2t-1)/t to (8t-1)/(4t),
a ratio 1+3/(8t-4) at least 1+3/(8n) since t ≤ n (add4).
Thus D(4Py) ≥ G D(y), G the product of gains times this lower bound.

The hypothesis forces Q > 4P. Set b = floor(Q/(4P)), m = 4Pyb.
Then b is positive and Q-4P < 4Pb < Q, strictly on the right by oddness.
The prescribed exponents are unchanged since none of 4,P,Q,b involves
any prescribed prime. Multiplication by b need not be coprime; instead
inject divisors d into divisors bd to show D(m) ≥ D(4Py) (extra).
Now m > (1-4P/Q)L, so sigma(1,m) > G D(y)(1-4P/Q)L,
at least (1+g/n) sigma(1,L) by hypothesis (finishD).

Failed intermediate attempts: a guessed sum comparison by injection name
was unavailable; the proof uses Finset.sum_image and sum_le_sum_of_subset.
Rewriting with id initially failed to match the summand; an explicit
lambda fixed it. An initial division rewrite also failed; field_simp
and exact_mod_cast handled the positive denominators. Removed unused
parameters and redundant tactic sequencing after the first successful check.
No outstanding proof gaps.
