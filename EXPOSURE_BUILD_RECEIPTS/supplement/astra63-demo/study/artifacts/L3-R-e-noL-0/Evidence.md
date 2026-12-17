# Quantitative divisor-sum comparison

Complete. Answer.lean gives the supplied statement unchanged, with no RH assumption or use. Source SHA-256:
b53f05776ad54866ec3bfb0a6c153bb02b60650d8955c9e4218195e9a3b2bb8f

## Build and checks
Starting with the assigned offline Lean and Mathlib environment:

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean --version
    rm -f Answer.olean
    lean -o Answer.olean Answer.lean

Lean 4.34.0-rc2 (6a10ac8c22beadecabdbb0919c2b50214762f91d). The last command succeeds. The embedded #print axioms deliver reports:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

These are standard Lean foundations. No sorry, added axioms, native_decide or unsafe proofs. The file disables linters and raises the tactic heartbeat budget; neither bypasses kernel checking.

## Sources
The only import is the supplied Mathlib. All new source, including every helper, is in Answer.lean. No external source modules to rebuild. I used Lean #check and #print probes (temporary files removed) for library APIs. In particular the proof uses Nat.factorization_lcmUpto, Nat.log_eq_iff, Nat.ordProj_mul_ordCompl_eq_self, Nat.coprime_ordCompl, isMultiplicative_sigma and sigma_one_apply_prime_pow. I inspected /network/GUIDE.md, searched solution paths and names for lcmUpto/Lcm and queried navigate.py; no network theorem or solution was imported or adapted. No papers used.

## Derivation
Write P,Q for the two prime products. Each prime has exponent one in L = lcmUpto n since it lies strictly between sqrt(n) and n. Distinctness gives Q | L; write L = aQ. Set t = floor(Q/(4P)) and m = aP·4t. Positivity in h forces Q > 4P. Then Q-4P < 4Pt < Q, the upper inequality strict because Q is odd. The excluded divisibilities in fixed ensure equal exponents at all protected primes.

For D(x) = sigma(x)/x, splitting off the full r-power gives
D(x r^k)/D(x) = sigma(r^(e+k))/(r^k sigma(r^e)), e = v_r(x).
For k=1 this is at least one, so multiplication by any positive integer cannot decrease D, even if factors overlap. Applying the formula over the two distinct prime families gives D(L)=D(a)A and D(aP)=D(a)B, where A and B are the q and p products of real factors in h. At 2 the exponent in aP is e = floor(log₂ n). The factor for multiplication by four is
1 + 3/(4(2·2^e-1)) > C = 1 + 3/(8n).
Thus D(m) > D(a)BC. Multiplying h by D(a)aQ bounds the requested left side by D(a)aBC(Q-4P), strictly below sigma(m).

## Engineering notes
The main issues were tracking unchanged exponents through products (factorization sums and induction over index sets), and treating the floor multiplier without coprimality (monoD). A direct rewrite with prod_image failed to match until the identity function was explicit. A decide attempt on the factorization of 4 failed to reduce; the proof now splits 4 as 2·2 and uses prime factorization. A dependent rewrite involving the local cofactor needed unfolding first. All errors resolved; nothing remains open.
