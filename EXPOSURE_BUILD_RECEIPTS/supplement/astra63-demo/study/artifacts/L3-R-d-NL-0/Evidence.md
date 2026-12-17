# deliver — complete

The sole proof source is /work/Answer.lean. I kept the supplied statement
and added import Mathlib, a noncomputable section for real-valued definitions,
helper definitions and lemmas, a local heartbeat allowance, the proof, and
#print axioms deliver. No local dependencies, external proof sources, papers,
or modifications of Mathlib. No RH input or other conjecture. I used the
preinstalled Lean/Mathlib environment, including scratch #check queries
(removed C.lean). The supplied library is compiled; no separate library
source is needed beyond this environment. All new dependency source is
inline in Answer.lean.

## Rebuild from source in the assigned environment

    cd /work
    export LEAN_PATH=/work:/generic/batteries:/generic/Qq:/generic/aesop:/generic/proofwidgets:/generic/LeanSearchClient:/generic/plausible:/generic/mathlib
    lean --version
    rm -f Answer.olean
    lean -o Answer.olean Answer.lean
    sha256sum Answer.lean /generic/mathlib/Mathlib.olean

Lean 4.34.0-rc2, x86_64-unknown-linux-gnu, commit
6a10ac8c22beadecabdbb0919c2b50214762f91d. The build succeeded and printed:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

SHA256 in the order above:

    b9f67f74f17484e043f244a5340dab2a6028a2b26402619200c051ed271caf55
    877611dbddbaf2f9038a38fd36ae91ce682361b6ce13fa3fcec22a9c3b66a512

## Construction and formalization

Write L = lcmUpto n, P and Q for the prime products. By
Nat.factorization_lcmUpto and Nat.log_eq_of_pow_le_of_lt_pow each
listed prime has exponent one in L. Pairwise coprimality gives L = BQ.
The hypothesis h forces Q > 4P by positivity. Set t = floor(Q/(4P))
and m = BP·4·t. Then t is positive, and
L(1 - 4P/Q) < m < L: use Nat.lt_mul_div_succ for the first strict
bound and Nat.mul_div_le with oddness of Q for the second. Exponents
at fixed primes are unchanged by Nat.factorization_mul because none
divide Q, P, 4 or t.

For F(x) = sigma_1(x)/x and G(r,a) = sum of r^j for 0 ≤ j ≤ a,
fStep splits off r^a with a the exact exponent via
Nat.ordProj_mul_ordCompl_eq_self and Nat.coprime_ordCompl. Using
ArithmeticFunction.isMultiplicative_sigma and sigma_apply_prime_pow,
the multiplier for adjoining r^k is G(r,a+k)/(r^k G(r,a)).
For k=1 this is 1 + 1/(r G(r,a)), so F cannot decrease on multiplication
by t (Nat.recOnMul). This avoids any coprimality requirement on t.
Applying the formula over a finset of distinct primes (fProd) gives
F(L)/F(B) and F(BP)/F(B) equal to the q and p products in h respectively.
The exponent a of 2 in BP is still log base 2 of n rounded down, since
all listed primes exceed 2. Thus G(2,a) = 2^(a+1)-1 ≤ 2n by
geom_sum_mul and Nat.pow_log_le_self. The multiplier for 4 is
1 + 3/(4 G(2,a)) ≥ 1 + 3/(8n). Multiplying h by F(B)L and applying
the strict lower size bound now proves the desired strict inequality
(combine and unF).

During development the initial fMono induction swapped the two
Nat.pos_of_mul_pos projections; reversing them fixed the type errors.
In fFour, linarith initially distinguished the cast of natural 2 from
real 2; push_cast resolved this. In sizes, field_simp already closed
an equality so I removed a redundant ring. No unresolved goals.
