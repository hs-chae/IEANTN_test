# Reproduction and scope

- Standalone argument: /work/Proof.md. The explicit benchmark takes exactly the real-endpoint occupancy statement in the question as granted. The optional independent check uses /papers/Dusart2018.txt, Prop. 5.4 (threshold 89693), and the finite calculation below. The asymptotic extension uses only the PNT, e.g. Cor. 5.2 (5.3) there, sandwiching pi(y)/(y/log y) between 1+1/log y and 1+1.2762/log y for y >= 599. Article DOI 10.1007/s11139-016-9839-4; see /papers/catalogue.json. /papers/Dusart2018Corrigendum.txt concerns Thm. 3.5, not an alternate statement of either cited result. Both citations are unconditional; no conjectural estimates used.
- Contributions here: surplus product to round with arbitrary protected primes, parameter/count rule, explicit specialization including 2, and matching minimax asymptotic via charging for deleted size. No literature priority claim.
- Pitfalls: exact product matching is unnecessary but merely approximating within a constant factor would lose the gain; 19 removals against 30 promotions leave order n^4 for rounding. Straight flooring could change protected exponents or hit equality; use the open interval and inclusion-exclusion. The asymptotic upper bound must allow primes above n as well as higher prime powers; both are dealt with by the charge or tail bounds.

Run from /work:

    /usr/bin/python3 check.py

No build, dependencies outside standard Python, or optimization flags. Ordinary computational checks, not formal source verification. First assertions use rational arithmetic at the worst endpoint (inverse powers and rounding loss decrease with n, count margin increases). Sieve semantics and correctness are in the proof. Minimum returned (9,11562).

Remaining tests represent m by (P,Q,t) relative to L. Trial division through integer square root decides primality because composites have a factor in that range. Lists take the first 30 eligible primes ascending above sqrt(n) and first 19 descending from n in the proof ranges, endpoints via integer flooring. Starting at floor((B-1)/A) and decrementing gives the largest allowed t, checked by cross multiplication and the loop condition. The exact lower ratio tested is At/B times the product of local F changes before multiplying by t, valid by monotonicity; no factorization of t needed.

At n=133679844 with first six primes protected, then six smallest primes above sqrt(n), then six largest at most n, the floors of n times (lower ratio minus one) were respectively 10,9,10. At n=133679845 with {2,11579,2147483647} it was 10; at n=10^10 with empty protection it was 10. All assertions passed. Tests are illustrative, not the proof of uniformity. No benchmark gap known. The finite coefficient is not claimed optimal; a zero leading constant in the limit does not decide smaller-order behavior.
