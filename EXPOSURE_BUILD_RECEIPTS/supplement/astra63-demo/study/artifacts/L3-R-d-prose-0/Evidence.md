# Verification

All new source is in /work/Answer.lean (SHA256
1bce8236899e07ca4713929cfa0eb1d0a5cb628fb18b3a31341608eadefe3836).
No local dependencies besides this file. The only import is Mathlib,
the precompiled offline installation supplied for this task, unmodified.
Lean 4.34.0-rc2, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d.

Rebuild from source in the supplied environment:

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -o Answer.olean Answer.lean

Final run succeeded without warnings. The last command in the source,
#print axioms deliver, printed:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

No remaining proof gaps. No use of RH or prime distribution estimates.

## Sources and derivation

Used the user statement unchanged and the algebraic construction in
/network/GUIDE.md, section "Least common multiples". No paper or external
code used. The Lean proof is new. Compared with the guide's criterion,
we carry the factor 1+g/n through the comparison and verify the fixed
valuations by explicit factorization. We also prove monotonicity under
multiplication directly by injecting divisors, rather than using the
full Euler product.

Write L = lcmUpto n. With P,Q,A,B as in the guide, all six primes
have exponent one by Nat.factorization_lcmUpto and Nat.log_eq_one_iff.
Thus Q divides L (compare factorizations pointwise), and R = L/Q
retains each p exponent and the exponent of 2, but has zero q exponents.
The inequality forces 4P<Q. Put u = floor(Q/(4P)), M = 4PuR.
Since Q is odd the remainder is nonzero and it is strictly below 4P.
Hence (1-4P/Q)L < M < L. Primes in S divide none of 4,P,u,Q,
so their valuations in M and L are exactly those in R.

Set H(x)=sigma(1,x)/x. Multiplying divisors by y gives H(yx) >= H(x)
for positive integers. Hstep splits off the exact prime power using
Nat.coprime_ordCompl and isMultiplicative_sigma. Hprod iterates over
distinct primes. By sigma_one_apply_prime_pow the ratios for raising
exponents 0 to 1 and 1 to 2 give H(L)=B H(R), H(PR)=A H(R).
For k=log base 2 of n rounded down, H(2^k)=2-1/2^k.
Adding two exponents raises that value by 3/(4*2^k), at least
3/(8n) times its old value. Thus H(M) >= A(1+3/(8n))H(R).
Applying the assumed inequality and the strict lower bound on M proves
the desired strict comparison (finishGain).

## Engineering notes

I queried the installed declarations using #check and #print in a
temporary Lean file. The first divisor-image attempt reversed the
function parameters of sum_image. An initial combined two-power lemma
timed out even with increased heartbeats; splitting out the ratio
inequality, unfolding H for positivity, and instantiating Hstep
explicitly resolved this. The cancellation equality also needed
symmetry. In the final comparison rewriting L failed against the
unfolded lcmUpto expression; an explicit change fixed the match.
Temporary probes and intermediate drafts are not dependencies.
