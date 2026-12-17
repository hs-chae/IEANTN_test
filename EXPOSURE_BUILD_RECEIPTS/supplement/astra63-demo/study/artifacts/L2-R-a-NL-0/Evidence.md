# Sources and checks

The benchmark uses only the granted nine-prime input (all real y >= 11562, ratio 101/100). No RH. The growing bound and sharp asymptotic use Dusart (2018), DOI 10.1007/s11139-016-9839-4, Corollary 5.3 (5.5) p. 242: lower x/(log x-1) from 5393, upper x/(log x-1.112) above exp(1.112). Checked /papers/catalogue.json and /papers/Dusart2018.txt (lines 1369 onward; published edition /papers/Dusart2018.pdf); /papers/Dusart2018Corrigendum.txt corrects Theorem 3.5, not these statements. For a redundant occupancy check use also Proposition 5.4 on that page: prime in (y,y(1+1/log^3 y)] from 89693. Nine consecutive intervals of ratio 1.001 suffice there since e^10 < 89693 and 1.001^9 < 1.01.

Contributions here: parameterized exchange and multiplicity by rounding with exclusions, explicit constants, growing protection, and matching asymptotic upper and lower bounds by prime-copy charges. Merely comparing normalized divisor sums would miss the size loss. Rounding down once could violate protection; a reserved interval solves both problems. Multiplying by the filler could restore deleted factors, so multiplicity counts distinct fillers for one fixed exchange only. A vanishing leading constant does not settle smaller scales; no exact finite optimum claimed.

## Reproduction

In /work run `/usr/bin/python3 test.py` without optimization. Ordinary exact integer and Fraction semantics, no compilation or external packages. This is corroboration, not formal verification. The check function evaluates the exchange bound at the lower endpoint for even a (and fixed ratio); C and the count bound are nondecreasing by the exponent test. Additional assertions check rational comparisons. The sieve crosses out composite multiples from each prime square (every composite has a least prime factor at most its square root). Binary searches count primes through floor(101y/100) minus those through y; for real arguments rounding y down keeps the lower prime cutoff and cannot increase the upper cutoff. The sieve limit covers the whole finite check.

Trial division uses that same complete list through the needed square root. Three trials skip protected primes near both cutoffs, include small primes and a prime above n, and construct 32 witnesses each in factored form bL/R. Starting at the largest integer below each block's upper endpoint and decrementing until coprime finds a valid filler by inclusion-exclusion; block and size tests are explicit. The variable f is exactly F(L/R)/F(L) by prime-power ratios. Thus n(fb/R-1) certifies a lower bound, not necessarily equality, without materializing L.

Observed output:
~~~
benchmark floor(c), multiplicity 15 148
minimum occupancy, first integer attaining 9 11562
133679844 [2, 3, 11579, 11587, 133679831, 1000000007] floor minimum certified c over 32 23
133679845 [2, 3, 11579, 11587, 133679831, 1000000007] floor minimum certified c over 32 23
399999999 [2, 3, 20011, 20021, 399999959, 1000000007] floor minimum certified c over 32 24
~~~
