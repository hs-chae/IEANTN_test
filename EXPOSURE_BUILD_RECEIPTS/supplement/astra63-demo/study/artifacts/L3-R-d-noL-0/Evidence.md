# Evidence for deliver

Complete, unconditional. The requested statement is unchanged. No use of RH,
including in the prime estimates: the existence of suitable triples is not
asserted here. All new declarations are in /work/Answer.lean, SHA256
92a6e001c701e4b15f20a679dddac65f78703be015ca974e7d0da684384145f2.
Only import: the assigned offline Mathlib (umbrella Mathlib.olean SHA256
877611dbddbaf2f9038a38fd36ae91ce682361b6ce13fa3fcec22a9c3b66a512).
Lean 4.34.0-rc2 commit 6a10ac8c22beadecabdbb0919c2b50214762f91d.
I inspected /network/GUIDE.md, Lcm listings/navigation metadata and searched
solution paths for lcmUpto; no solution text or paper was used. No external
source dependencies added or modified. I used Lean declaration queries
(temporary C.lean, removed) and wrote the proof from scratch.

## Rebuild in assigned environment

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    rm -f Answer.olean
    lean -o Answer.olean Answer.lean
    printf 'import Answer\n#print axioms deliver\n#check deliver\n' | lean --stdin

Both compilation and reimport succeeded; both axiom reports:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

## Derivation and proof engineering

Write D for the real-valued sum of divisors, L for lcmUpto n, P,Q
for the two prime products, a,b for the products of A,B in the source
(the p and q correction factors in h). Nat.factorization_lcmUpto and
Nat.log_eq_one_iff give exponent one for all six primes. All exceed two:
p0 = 2 would force n < 4 despite p2 < q0 < n. By strict monotonicity
and separation we can peel off Q, writing L=Qx, D(L)=Q b D(x),
and later raise each p exponent, D(P·4x)=P a D(4x).
Both finite inductions use splitD, which takes out the exact prime part
via Nat.coprime_ordCompl and applies isMultiplicative_sigma and
sigma_apply_prime_pow. valOther tracks exponents unaffected by each step.

For k=log base 2 of n rounded down, the exact two-part of x is 2^k.
D(2^k)=2·2^k−1 ≤ 2n and D(2^(k+2))=4D(2^k)+3, hence
D(4x) ≥ 4(1+3/(8n))D(x). With t=floor(Q/(4P)), we have
4Pt < Q by oddness and 1−4P/Q < 4Pt/Q by the strict remainder bound.
The latter and h give
(1+g/n)D(L) < t P a 4(1+3/(8n))D(x).
This proves t positive before using scaleD: multiplying divisors by t
injects them into the divisors of the multiple, so no coprimality with t
is needed. Thus m=t·P·4x works. The exclusions in fixed keep all
specified valuations unchanged by removal and multiplication.

Intermediate failures: unrestricted simp in splitD introduced a zero-factor
disjunction; simp only followed by ring fixed this. A convert proof in
finishD left mismatched goals; an explicit calc separates rearrangement
from strict multiplication. omega needed q0 < n instantiated explicitly
for the small-prime contradiction; the zero quotient case used
Nat.eq_zero_of_le_zero instead of omega. No open proof obligations remain.
