# Quantitative divisor sum

Complete. Answer.lean (SHA256 379c2d0d733c7bcdd4174b73634ab181808c3cb63f7ccae38ec2c7b2448579c9)
has the requested statement unchanged, original helper proofs and a final axiom check.
No other local modules. Rebuild in the supplied offline environment (Lean 4.34.0-rc2, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d, preinstalled Mathlib):

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -o Answer.olean Answer.lean

Exit 0, no warnings:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

## Sources

Only import: Mathlib as supplied, unchanged. Used Lean declaration queries for
the APIs including Nat.factorization_lcmUpto, Nat.coprime_ordCompl,
isMultiplicative_sigma, sigma_apply_prime_pow and sigma_one_apply.
Consulted /network/GUIDE.md, the Lcm node listing, searched Solutions for
lcmUpto (no hits), and read /network/IEANTN/Nodes/Lcm/v1/Conclusions.lean
for background (Tao's three-prime exchange idea). No network code copied
or imported; no papers or conditional inputs. All additional source is
inline, including the quantitative refinement and fixed valuations.

## Derivation and engineering

Write L=lcmUpto n, P=product p, Q=product q, a=L/Q, k=floor(Q/(4P)).
All six primes are odd and occur exactly once in L by the log formula.
The q's are pairwise coprime so aQ=L. Let A and B denote the p and q
real products in the hypothesis respectively. Splitting off a full prime
power before applying multiplicativity (shift), then inducting over the
finite set (many), gives

    sigma(L)=sigma(a) Q B,   sigma(aP)=sigma(a) P A.

For e=log base 2 of n rounded down, aP has 2-exponent e. Multiplication
by 4 changes the local sum from 2*2^e-1 to 8*2^e-1, four times the old
sum plus 3. Since 2^e <= n this gives a factor at least
4C with C=1+3/(8n). From h and Q-4P < 4Pk we obtain

    (1+g/n) sigma(L) <= sigma(a) A C (Q-4P) < sigma(aP) 4 C k.

This also proves k positive. No coprimality for k is needed: sending each
divisor d to dk gives sigma(4aPk) >= k sigma(4aP). Thus m=4aPk works:
4Pk <= Q is strict by oddness, and the changed factors avoid every s
in S by fixed.

Initial product rewriting failed on association; commuting inside the
inserted product first fixed it. A redundant ring step after field_simp
failed because the goal was already closed. The fixed-prime simplification
initially missed local abbreviations P,Q,k; explicitly changing the three
nondivisibility types resolved this. No remaining proof gaps.
