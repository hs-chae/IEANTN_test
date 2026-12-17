# Evidence and scope

Proof.md contains the complete argument. Contributions here (not a priority claim): the parameterized transfer and its explicit 14-prime, c=8, cubic multiplicity specialization; the matching first-order upper and lower estimates under growing protection, and worst-budget curve. No optimization of finite constants is claimed. When the curve vanishes the result does not resolve the next scale or sign.

## Sources

* The assigned unconditional occupancy statement, exactly (y,1.01y] for all real y >= 9968, count >= 7, is taken as granted; the explicit conclusion needs nothing else about primes.
* /papers/catalogue.json consulted for editions. /papers/Dusart2018.txt (text edition of /papers/Dusart2018.pdf), Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, DOI 10.1007/s11139-016-9839-4. Theorem 5.1, expansion of pi from 4 billion onward, used only for pi(x) ~ x/log x in the further consequence. Proposition 5.4, x >= 89693, prime in (x,x(1+1/log^3 x)], consulted for cross-check of occupancy: log x > 11 there, and iterating with left endpoints multiplied by 1+1/1331 gives seven disjoint intervals within the desired one. /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5; no numerical formula from that theorem used here. Reliance is at published unconditional theorem level, not a re-verification of proofs.

## Reproduction

In /work, no build or third-party packages:
    
    /usr/bin/python3 check.py > rerun.txt && diff -u checks.txt rerun.txt

Ran with Python 3.10.12, assertions enabled. Ordinary computational checks, not formal verification. The mathematical proof does not require running code. Semantics: unbounded integers, rational Fraction arithmetic and integer square roots.

* check_bounds checks nG and the transfer count bound divided by n^3 at N=9968^2. Both are nondecreasing from N: the gain denominator after normalization decreases, and the normalized positive count term has exponent b-a/2-5 >= 0 while the negative term shrinks in magnitude. Floors respectively after scaling gain by 1000 and leaving count ratio unscaled: 8365 and 218592352088.
* finite_input uses all candidates through 100000 with trial divisors through floor(sqrt(x)), sufficient by pairing factors. The difference of two right insertion indices counts primes strictly above j through floor(101j/100), within the table. For j <= y < j+1 the excluded integers are unchanged and the upper endpoint cannot decrease. Minimum from 9968 through 89693 is seven, attained at 9968; at 9967 only six. Also checks the rational constants for the analytic join (exponential series tail from degree four bounded geometrically).
* example tests five n including the threshold, each with four protection patterns: two primes from each end, fourteen at either end separately, and thirteen small primes including 2 plus one above n. It builds exact factored witnesses via P,Q,t; the lists are ordered and disjoint by the endpoint checks. Starting at the greatest integer strictly below B/A it decrements to the first allowed t. Checks include the open relative interval, coprimality, and the lower bound (m/L) times F((L/B)A)/F(L) via the local products. Thus no factoring of t or expansion of L is needed. All 20 passed, minimum floor of n times certified relative excess 16.

## Objections and repairs

Two primes above sqrt(n) already outweigh a single deleted prime, so naive paired swaps cannot supply near equality from below. Extra deletions give rounding room while keeping the normalized divisor gain positive. Just rounding down can violate protection (ten skips at 100000050 in the fourth test); inclusion-exclusion controls this even for arbitrarily large protected primes. Requiring the rounding multiplier to avoid all changed factors is unnecessary by monotonicity under divisibility. The asymptotic upper bound separately prices every exponent, including primes outside L, so it is not restricted to witnesses of the constructed form.
