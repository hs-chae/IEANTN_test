# Evidence and reproduction

The proof is analytic. No machine result or RH is required beyond the trust granted for the occupancy input. The only input to the finite bound about primes is the supplied statement for real y >= 9968, seven primes in (y,1.01y]; its described sieve/Dusart derivation was not independently recertified. The separate asymptotic result uses /papers/Dusart2018.txt, Theorem 5.1 (lines starting at 1171; x >= 4 billion, absolute remainder inside parentheses at most 7.32/log^3 x), DOI 10.1007/s11139-016-9839-4. The supplied /papers/Dusart2018Corrigendum.txt concerns earlier formulae (Theorem 3.5), not a replacement for this prime-count estimate. No other paper is used.

Contributions here: stacked occupancy with ranked costs, a free integer multiplier and simultaneous exclusion of protected factors; an explicit multiplicity bound; and a matching upper/lower asymptotic via local exponent prices, including the worst-case protection profile. Directly requiring near-equality of the two prime products would leave a precision gap: occupancy at percent scale does not give 1/n precision. The extra removed factors provide room for rounding, and monotonicity of sigma(t)/t under divisibility (not ordinary order) avoids any smoothness requirement on the multiplier. The two lists might overlap for general parameters, which is why the proof removes first.

Run in /work:
    
    /usr/bin/python3 check.py

No build or dependencies beyond standard Python 3; do not disable assertions. This is reproducible exact arithmetic, not formal verification. In bounds, inputs are integral except rational R,d. U,V are the theorem ranks. With T integral, n >= T^2, the scaled log gain lower bound is smallest at T^2 by monotonicity, as is the count bound under the checked exponent condition. The code uses rational powers with integer exponents and floor division; the decimal digit length minus one for positive floored count gives a lower power-of-ten exponent. Results (same T, d=1; all weaker occupancies follow immediately from the given one):

    K R     h   a   b   gain floor   count exponent
    7 1.01  7 168  91       30             34
    7 1.01  4 168  91       31             34
    7 1.01 20 168  91       23             31
    6 1.01  7 144  79       23             35
    7 1.012 7 140  77       22             35

The three witness tests use trial division through the integer square root (a composite has a divisor there), skip S, and decrement from the greatest integer strictly below Q/P until coprime to the protected product. The interval assertion checks the result. The lists are checked disjoint, so lower is m/L times the exact normalized divisor-sum change before the multiplier, a lower bound after it. No L expansion or factorization of z is necessary. Output gives n,S,z and floor of n times (lower minus one): respectively 51,53,54 at 99361024,99361025,100000000. The ordered lists are reconstructible from n,S. All assertions passed.

No benchmark gap remains. The asymptotic does not decide the sign when protection wipes out the leading term, and no optimal finite constant is claimed.
