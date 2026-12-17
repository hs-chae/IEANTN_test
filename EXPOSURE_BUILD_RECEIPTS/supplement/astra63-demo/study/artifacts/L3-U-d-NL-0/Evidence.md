# deliver — complete

Answer.lean (SHA256 5430cb222bc427209d4c5d3f26e07ac49faf92431320441127f89bee4ddc1375)
contains the assigned statement unchanged, all new helper results and the proof.
Only import: Mathlib from the supplied offline LEAN_PATH. No edits to dependencies,
external sources, papers, conditional results, or additional libraries. Used Lean
#check queries for library signatures (temporary scratch file removed).
Key APIs include Nat.factorization_lcmUpto, Nat.log_eq_one_iff,
Nat.factorization_le_iff_dvd, Nat.factorization_prod_apply,
Nat.ordProj_mul_ordCompl_eq_self, Nat.not_dvd_ordCompl,
ArithmeticFunction.isMultiplicative_sigma and sigma_one_apply_prime_pow.

## Clean build in supplied environment

Lean 4.34.0-rc2 (6a10ac8c22beadecabdbb0919c2b50214762f91d).

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    rm -f Answer.olean
    lean -o Answer.olean Answer.lean

Rebuilt successfully (exit 0); final #print axioms output:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

## Derivation and proof engineering

Write L = lcmUpto n, P and Q for the products of p and q.
All six primes have exponent one by the logarithm formula. Factor L = Qa;
take b = floor(Q/(4P)), m = b·4Pa. As Q is odd, 4Pb < Q.
For fixed primes the exponents on both sides equal those in a by additivity.

Writing V for the real divisor sum and A,B for the p,q correction
products in h, prime-power geometric sums give V(L)=QB V(a),
V(Pa)=PA V(a). prodV proves both by finset induction using
distinctness to preserve the next exponent. The exponent e of two
in Pa satisfies 2^e ≤ n. Multiplication by four gives ratio
4 + 3/(2^(e+1)-1) ≥ 4(1+3/(8n)).
Even without coprimality V(bt) ≥ b V(t), by prime multiplication
and Nat.recOnMul. Now 1-4P/Q < 4Pb/Q by the remainder bound.
Substitution into h and multiplication by Q V(a) gives the strict
win, which also forces m positive since V(0)=0.

An initial expanded two-adic proof hit a heartbeat timeout; gainAux
instead factors off the odd part once and treats e abstractly.
An untargeted sum_range_succ' rewrite expanded the wrong sum;
extra specifies the index. A redundant unfold in the final positivity
proof failed after elaboration had already expanded the function;
removed it and reran Lean. No remaining gaps.
