# Verification

Answer.lean SHA256 be766b0a98855df03843f14363728ec029f8f8537157e1c39f9220dd8de77b40
contains the requested statement unchanged, all new helper proofs and the
axiom query. Only import: Mathlib (provided offline environment, unchanged).
No additional dependencies. Rebuild from clean local source:

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    rm -f Answer.olean
    lean --version
    lean -o Answer.olean Answer.lean

Lean 4.34.0-rc2, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d.
Final compilation exited 0, no warnings, output:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

No remaining proof gaps. No conditional number theoretic inputs.

## Source and derivation

Used the “Least common multiples” algebraic criterion paragraph in
/network/GUIDE.md for the construction, not its prime interval discussion.
No papers or external proofs used. Adapted it to keep the quantitative
multiplier and protected valuations, and worked directly with sigma.

Write L=lcmUpto n, P,Q,A,B as in the guide, C=1+3/(8n).
Nat.factorization_lcmUpto and Nat.log_eq_one_iff give exponent one
for all six primes. They are odd since the ordering and n < p₀²
exclude p₀=2. Thus Q divides L by pointwise factorization comparison.
Set x=L/Q, u=Q div (4P). Positivity in h forces Q>4P.
Then u>0 and Q-4P<4Pu<Q (strict upper bound by oddness).
So m=4Pux is positive and below L; fixed excludes every changed factor.

The key bookkeeping step (boost) is induction over a subset of the
triple. Its product avoids the next prime, so splitSig can separate
that prime power by coprime multiplicativity at the original exponent.
The prime-power sums give sigma(L)=QB sigma(x) and sigma(Px)=PA sigma(x).
For k=log base 2 of n rounded down, the exponent in Px,
sigma(2^k)≤2n and sigma(2^(k+2))=4 sigma(2^k)+3.
Hence sigma(4Px)≥4C sigma(Px). Injection d ↦ ud of divisors gives
sigma(m)≥u sigma(4Px) even without coprimality. Multiplying h by
Q sigma(x) bounds the desired left side by (Q-4P)AC sigma(x),
strictly less than 4PuAC sigma(x).

## Debugging

Initial omega failed after expanding a power only in a hypothesis;
expanded it in the goal too. Early normalization erased the exponent
one before sigma_apply_prime_pow could match; now apply that lemma
first with simp only. Explicit change steps align local product aliases
with fixed for rewriting. Temporary API probes and failed drafts are
not build inputs.
