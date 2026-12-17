# Verification of deliver

Complete. The statement of deliver is unchanged. Answer.lean is self-contained
apart from the supplied Lean/Mathlib installation. The only import is Mathlib.
The local maxHeartbeats setting on deliver raises a resource limit, not a
logical assumption.

## Reproduction

In the assigned environment with the preinstalled offline LEAN_PATH:

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean --version
    lean Answer.lean
    sha256sum Answer.lean

No project build or previously compiled local modules are needed. This was
run on the final source after removing all scratch files, including Base.olean.
Lean 4.34.0-rc2, x86_64-unknown-linux-gnu, commit
6a10ac8c22beadecabdbb0919c2b50214762f91d. Exit status 0. Output from the
final #print axioms:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

SHA256: f05c9c7de4ddf7df7cd0b48ad432713df230c0bde1331e1345a3dd94e53fbdd7

## Source and development

The user supplied the theorem. All helper proofs and the proof body were
written for this task. I read the opening of /network/GUIDE.md and searched
for lcmUpto file names in /network; no library solutions or challenge proofs
were used. No papers, outside sources, or conditional number theory results
were used. Mathlib declarations were inspected with #check and #print.
Key inputs include Nat.factorization_lcmUpto, Nat.log_eq_of_pow_le_of_lt_pow,
Nat.factorization_le_iff_dvd, ArithmeticFunction.sigma_apply,
sigma_apply_prime_pow, isMultiplicative_sigma (map_prod and
map_mul_of_coprime), and geom_sum_mul. The helpers were first tested as
Base.lean, then incorporated under LcmStability in Answer.lean. No external
dependency was modified or added.

## Derivation

Write D for the sum of divisors, L for the LCM, P and Q for the two
products. Each listed prime r satisfies r ≤ n < r², hence its valuation
in L is one. Thus L = a P Q with pairwise coprime factors. P and Q are
odd (even the least p must exceed 2 by the order and square bounds).
Put t = floor(Q/(4P)). Positivity of the left side of h forces Q > 4P,
so t is positive. Since Q is odd,

    Q - 4P < 4Pt < Q.

Use m = t (4a P²). The right inequality gives m < L; for each fixed
prime the only contribution to either valuation is from a.

Let E be the product of the p corrections in h, H the product of the q
corrections, F = 1 + 3/(8n), and G = 1 + g/n. Prime-power sums give

    D(Q) = Q H,     D(P²) = P D(P) E.

If 2^k exactly divides a then 2^k ≤ n by comparison with L. The ratio
D(4a)/D(a) is 4 + 3/(2^(k+1)-1), at least 4F. Multiplication by t
injects the divisors of x into those of tx, so D(tx) ≥ t D(x), even if
t shares factors with x. Consequently h and the strict floor bound give

    G D(L) ≤ D(a) D(P) E F (Q - 4P)
           < t (4 F D(a)) D(P²) ≤ t D(4a P²) ≤ D(m).

## Difficulties and corrections

A guessed injection lemma Finset.sum_le_sum_of_inj was unavailable;
ds instead compares the image finset by inclusion and rewrites its sum.
In the two-power calculation, simplification initially left the real
factor 2 - 1 and an unexpanded power 2^(k+2); explicit normalization
and repeated pow_add fixed the arithmetic. An unrestricted mul_assoc
rewrite in the fixed-prime goal reassociated the wrong product; specifying
a, P, Q made the two common cofactors match. No remaining proof gaps.
