# Verification of deliver

Complete, with no outstanding proof obligations. Answer.lean SHA-256:
46f46eb14c3b97432b32ddca55df32f7a417f0576e5d7c9719322571418ad166

From the supplied offline environment, rebuild/check from source:

```sh
cd /work
export LEAN_PATH=/work:$LEAN_PATH
lean --version
lean Answer.lean && sha256sum Answer.lean
```

Ran successfully (exit 0), Lean 4.34.0-rc2, x86_64-unknown-linux-gnu,
commit 6a10ac8c22beadecabdbb0919c2b50214762f91d. Final command in the file,
`#print axioms deliver`, gave:

```
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Sources and changes

The theorem statement is from the prompt, unchanged. The witness and local
factor argument follow /network/GUIDE.md, “Least common multiples”, algebraic
criterion paragraph. Here the extra factor 1+g/n is retained and the excluded
prime conditions are used to prove exact valuation equalities. No RH,
prime interval estimates, paper requests or external code. All new Lean
source including helpers is in Answer.lean. Only import: supplied Mathlib,
unchanged. Used Lean #check probes during development (not dependencies).
Key library inputs: Nat.factorization_lcmUpto, Nat.log_eq_one_iff,
Nat.factorization_le_iff_dvd, Nat.factorization_prod, Nat.coprime_ordCompl,
Nat.ordProj_dvd, isMultiplicative_sigma, sigma_apply_prime_pow,
Nat.recOnMul, Nat.geomSum_eq, Nat.pow_log_le_self, Nat.lt_mul_div_succ
and Nat.mul_div_lt_iff_not_dvd.

## Derivation and proof engineering

Write P,Q for the products and A,B for the corresponding real products
in the hypothesis (A for p). Put D=4P, u=floor(Q/D). Positivity forces
D<Q. All six primes have exponent one in L=lcmUpto n by the integer
log formula. They exceed two (p0=2 would imply n<4 despite q2<n).
Thus Q divides L; write L=Qx. Since Q is odd, Q-D<Du<Q. Take m=uDx.
At each designated prime the factors Q,u,4,P contribute zero exponent,
so m and L both have the exponent in x.

For H(t)=sigma(t)/t, astep splits off the full prime power before
multiplying by another power of that prime. This avoids assuming u is
coprime to anything: age proves H cannot decrease, by induction on
multiplication and the prime-power geometric sum. Finset induction
(changeprod) uses injectivity to keep each not-yet-used exponent unchanged.
Thus H(L)=B H(x), H(Px)=A H(x). At two, e=floor(log base 2 of n)
is unchanged in Px. H(2^e)=2-2^(-e), so raising e by two adds
3/(4·2^e), at least 3/(8n) times the old factor. Hence
H(m) ≥ A(1+3/(8n))H(x). Multiply the assumed inequality by H(x)Qx
and use Q-D<Du for strictness.

Initial sum_range_succ' rewriting expanded the wrong geometric sum;
specifying the index e+1 fixed it. An unrestricted associativity rewrite
in the final bound also hit the real product instead of the natural
one; specifying mul_assoc 4 fixed the grouping. The final successful
check supersedes intermediate elaboration failures.
