# Evidence for deliver

Complete, unconditional. The requested statement is unchanged. All new Lean
source, including every auxiliary definition and lemma, is in Answer.lean.
The only import is Mathlib from the supplied offline installation. No extra
compiled dependency or paper is needed. I used the least-common-multiples
section of /network/GUIDE.md for the algebraic construction and local
estimates, not as a theorem; the proof adds the quantitative multiplier and
the fixed-prime conclusion. No prime interval or prime counting result from
the guide was used. I searched installed .ilean identifiers and used Lean
#check probes (temporary C.lean, removed) to locate Mathlib APIs.

## Rebuild and check

In the assigned environment, starting with the source alone in /work and
the provided LEAN_PATH:

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean --version
    lean Answer.lean

Lean 4.34.0-rc2, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d.
Final run exited 0 with no warnings. The file ends with #print axioms deliver;
output:

    'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]

SHA256 of Answer.lean:
d29068113578e1cac705cb672a36dbd2447fef1c126dd9e8b88e76ab6b28e35a
and of the supplied /generic/mathlib/Mathlib.olean:
877611dbddbaf2f9038a38fd36ae91ce682361b6ce13fa3fcec22a9c3b66a512.
Mathlib itself is prebuilt in this environment; the commands rebuild/check
the assignment, not Mathlib.

## Derivation and implementation

Write H(x)=σ(x)/x. By sigma_eq_sum_div and exact division on divisors this
is the sum of reciprocal divisors, so it increases weakly under divisibility.
It is multiplicative on coprime inputs by isMultiplicative_sigma.
Nat.factorization_lcmUpto and Nat.log_eq_one_iff give valuation one at all
six primes in L. The delicate product step (splitH) inducts on the index
finset: peeling off one prime leaves a coprime cofactor, and the other
valuations are unchanged. The same induction proves both the removal
formula and the gain from doubling each exponent, using
sigma_one_apply_prime_pow. Thus L=Qr, H(L)=F H(r), H(Pr)=E H(r), where
F and E are respectively the q and p factor products in the hypothesis.

Pr retains the two-adic valuation k of L. Splitting off t=2^k via
Nat.ordProj_mul_ordCompl_eq_self and Nat.coprime_ordCompl reduces Hfour
to the ratio (2-1/(4t))/(2-1/t) = 1+3/(4(2t-1)) ≥ 1+3/(8n), since t≤n.
Put D=4P. Positivity forces D<Q. Then W=D floor(Q/D) satisfies
Q-D<W<Q by the remainder bounds and oddness of Q. Set m=Wr.
The exclusions on each fixed prime make its valuation equal to that in r
on both sides. By divisibility H(m)≥H(D r)≥T H(r), T=E(1+3/(8n)).
Multiply the given inequality by H(r)L and use (1-D/Q)L<m to obtain
the strict claim (finishGain).

Some guessed lemma names for prime powers and divisors were unavailable;
the ordCompl API and Nat.divisors_subset_of_dvd sufficed. An initial bigVal
proof failed because Real.sqrt_lt needs two nonnegativity arguments;
Real.sqrt_lt' with explicit prime positivity fixed it. No outstanding gaps.
