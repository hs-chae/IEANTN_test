# Supplemental checks after the lock

These computations neither change the ranking nor complete an agent proof. References to lines in this file use the unmasked C4 manuscripts. Run python3 -IB -OO repro/abundance.py and python3 -IB -OO repro/cubes.py from the archive root.

## LCM and highly abundant integers

The statement at 83fd27cb, Proof.md 391–407, concerns positive integers n. L is the least common multiple through n and σ the ordinary sum of positive divisors. The classification is strict. If any positive m<L has σ(m)≥σ(L), L fails. The positive cases are exactly 1–70, 81–96, 125–148 and 169–172. A witness with strict improvement exists in every other case, and with ratio greater than 1+2/n for n≥16,384. The stronger last clause is a sufficient range.

**Positive cases.** For each of the 114 cases choose a nonnegative integer r. The choice uses a floating logarithm for speed only. A counterexample has σ(m)ʳ/mʳ⁺¹ greater than the same expression at L. The ratio for an exponent increment at p to i is

    (1 + 1/d)ʳ / p,     d = p(pⁱ−1)/(p−1).

This decreases with i and for the first increment decreases with p. Beyond pⁱ>r the ratio for the *next* increment is less than one, since the next d exceeds 2r and exp(1/2)<2. Compute the best local factor at each prime through 500. Stop after passing both n and r once the factor is less than 1/5000 of the running maximum. At that point the maximum is final. Let U realize the product of local maxima, V=σ(U), S=σ(L). The program checks by integer powers that

    T = (SU/(LV))ʳ U/L ∈ (1/5000,1],     (502/501)ʳ /501 < T.

Consequently no larger prime and no unexamined exponent can occur in a counterexample. Every possible change from U multiplies the objective by at most one. Keep each change whose factor is at least T, round the factor *up* to a multiple of 2⁻⁶⁰, and sort decreasingly. Traverse subsets with at most one change per prime. Round the running product upwards and T downwards on the same grid. Prune only when the upper estimate falls strictly below this lower threshold. Check the integer and divisor sum at every visited node by exact substitution. The 462,735 nodes include the empty choices. This is a second enumeration with exact relative factors independent of the author's logarithmic pruning.

**Exclusions.** Directly test the small ratios proposed in the submitted wit file using integer prime powers, exact divisibility and geometric sums. On a block [n,h] an alternative construction deletes a product Q of distinct primes between 2√h and n, and boosts smaller primes with product b<Q. A removed prime has exponent one. Every boost factor 1+1/d for σ(m)/m is bounded below by the one computed at h. For a fixed prime the selected exponents are consecutive because the ordering cost increases with the exponent. The ordering across primes only proposes candidates. Fill by floor(Q/b) without decreasing σ(m)/m. Disjoint supports give strict size loss. Thus the ratio of divisor sums is at least

    b floor(Q/b) × product of boost factors / product of (p+1) over removed primes.

The exact integer comparison at the left edge controls the whole block. Split at 16,384. The complement through 2²⁰ uses 225 singleton checks and 213 blocks. The check constructs its own primes.

**Tail.** For n≥2²⁰ use sixteen primes in (√n,1.12√n] and ten in (.98n,n]. For the first interval test √n=1024 and every prime left exit up to 2²⁰ by the independent sieve. From 2²⁰ the count theorem in CHECK.md with width 4 supplies both populations. Its guarantee is at least (1280640/1468387)·4·2ʲ/j⁴ >22 from j=20 and increases with j. The second interval uses the ten anchor primes in (.99·2²⁰,2²⁰] through 1.005·2²⁰ and then the width-4 window from .999n. That right end is at most n. With b the product of the sixteen primes and Q of the ten, b/Q <8/n². Boosting to exponent two gives d=p(p+1)<n/.79. Subtracting log(1+2/n) from the logarithm of the lower ratio leaves at least

    (16·.79 − 10/.98 − 2)/n − (16·.79²+9)/n² > 0.

This uses log(1−8/n²) ≥ −9/n². The tail relies on the stated published θ input and independent window check. It is a mathematical argument, without machine-checked source semantics.

## Strict open cube intervals

The finite portion of 27a67b2b, Proof.md 217–229, is unconditional. For real t in [2,408] multiply the number of primes in (t³,(t+1)³) by log(t)/t². The weight decreases and the count can only fall before the next right entry, including at that entry itself. Test 408 and each t=cuberoot(q)−1 in this interval for prime q, excluding q.

An independent odd sieve checks all 4,030,462 such events. Bracket t by integer cube roots on the 2⁻¹⁹ grid. Binary search the prime ranks at the two left bounds. For ambiguous primes p compare q−p−1 with zero and its cube with 27pq. The sign test is exact by cubing the threshold q=(cuberoot(p)+1)³ and monotonicity past p+1. A tie would force pq to be a cube. Use an upper grid point of step 1/128 to reject values rigorously above .986. At all survivors use step 2⁻²⁴⁹. For z/d compute log z minus log d using the rational log enclosure in repro/extremes.py. The 2k odd terms for k=71 have argument at most 1/3, each fixed-point power error below 4 units by geometric contraction and each divided term error below 6 units. The geometric tail is smaller than one unit after doubling, as checked in the routine. Compare both bounds against .986 and prove the floors after scaling by 10⁴⁵ agree.

All 2,578 low events give the same 54 successive suffix records as cube.out, including the minimum from 100 and the last failing open endpoint. This check stops at 408. Beyond it the manuscript invokes W2, finite-height estimates and the RH trapezoid proof K2. The independent replay of the finite portion cannot validate those premises.
