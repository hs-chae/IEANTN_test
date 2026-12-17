# Verification of deliver

All goals closed. RH is not used. Answer.lean is the entire new source;
SHA-256 c5ff7b98c50c80facbf08d6718249e59ddffd81dbd77fe2a8b6ba7d359697704.
The theorem at line 137 uses the assigned statement unchanged. I wrote the
helper definitions and proofs in the same file. No supplementary library,
external proof source, papers or generated proof dependencies. Only import:
the supplied Mathlib. I used temporary Lean #check queries on that installation
to find declarations and signatures; these are not build inputs. No changes
to Mathlib. Key uses include Nat.factorization_lcmUpto,
Nat.log_eq_of_pow_le_of_lt_pow, Nat.factorization_le_iff_dvd,
Nat.factorization_div, Nat.factorization_prod_apply, Nat.coprime_ordCompl,
isMultiplicative_sigma, sigma_one_apply, sigma_apply_prime_pow and Nat.geomSum_eq.

## Rebuild

With the assigned offline LEAN_PATH and Lean 4.34.0-rc2 (commit
6a10ac8c22beadecabdbb0919c2b50214762f91d), from source without local build products:

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    rm -f Answer.olean
    lean -o Answer.olean Answer.lean

Final compilation succeeded. The last line of source is #print axioms deliver;
output:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

## Derivation and implementation

Write L = lcmUpto n, P and Q for the two products, A = L/Q,
k = floor(Q/(4P)). Each listed prime has exponent one in L by the
log formula and the strict square bound. Also p₀ > 2 since n > 4.
Thus Q divides L; A has the p exponents one and q exponents zero.
The hypothesis has positive left side, forcing Q > 4P and k positive.
Take m = A P 4 k. Since Q is odd, 4Pk ≤ Q is strict, so m < L.
At protected primes all factors inserted or removed have valuation zero.

Write D for the divisor sum, U for the product of p corrections in h,
W for the q product on the left and V = 1 + 3/(8n).
The hard multiplicative step is to allow a prime already present:
shift splits off its exact power and cancels no unknown factors.
batch applies this by finite-set induction, using miss to show previously
inserted primes do not change the next exponent. Thus
D(L) = D(A) Q W and D(AP) = D(A) P U.
At 2 the exponent a in AP satisfies 2^a ≤ n. The local sum
d = 2^(a+1) - 1 becomes 4d + 3 after multiplication by four,
giving ratio at least 4V. No coprimality of k is needed:
Dmul injects divisors by multiplication by k. Hence
D(m) ≥ D(A) P U 4 V k. In contrast h bounds (1+g/n)D(L)
by D(A) U V (Q-4P), strictly smaller since Q < 4Pk+4P.

## Development failures resolved

An initial reverse rewrite by Finset.sum_image supplied the functions in
the wrong roles; Dmul instead proves a typed intermediate sum equality.
A positivity attempt for the subtraction cast in twoD did not recognize
a goal of the form 1 ≤ t; I reduced it to nonzeroness. A redundant ring
after field_simp in finishD caused a no-goals error and was removed.
An unused positivity argument in that helper was removed before final build.
No unresolved steps.
