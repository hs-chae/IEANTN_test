# Evidence and scope

- The exact real-endpoint occupancy for 11562, 9 and ratio 101/100 is taken directly as granted, not inferred from tests. The proof through the c=6 application needs no published prime estimate beyond this input.
- /network/GUIDE.md, "Least common multiples", gives the prior triple exchange, local normalized divisor-sum factors and rounding idea. The proof here uses a different exchange balance, without boosting 2. Simply rounding down can corrupt protected valuations even if all chosen primes avoid S. The surplus of deleted log-size permits an entire interval of multipliers and elementary inclusion-exclusion, also providing multiplicity. No coprimality with the exchanged primes is needed, by monotonicity.
- /papers/catalogue.json; /papers/Dusart2018.txt (edition /papers/Dusart2018.pdf), DOI 10.1007/s11139-016-9839-4, p.242 Cor. 5.3 (5.5): lower t/(log t-1) for t>=5393 and upper t/(log t-1.112) for t>exp(1.112), used only on the common smaller domain t>=5393. This published unconditional statement gives the stronger finite growing-budget result and all prime asymptotics used. /papers/Dusart2018Corrigendum.txt corrects typography in Theorem 3.5, not the cited statement. No conditional estimates used.
- Contributions here include the parameter rule and explicit budgets, the worst-protection limiting curve (log-size pricing matched by a rounded construction), and its blocking threshold when even primes are permitted. No priority claim.

## Reproduction

From /work run

    /usr/bin/python3 test.py

No optimizations disabling assertions. No build or dependencies beyond standard Python. Output after the two transfer checks (n, d, decrement from naive floor, floor of certified scaled gain):

    133679844 6   6 25
    133679844 9  15 36
    133679845 6   6 25
    133679845 9  15 36
    399999999 6  32 27
    399999999 9   0 39

The script tests exact rational inequalities including an alternative parameter tuple (ratio 1.005, counts 5, bands 29 and 14, d=7, budget 21); it does not assert that alternative occupancy. An initial d>=4 proposal failed the power comparison at the lower endpoint; the rule now requires d>=6.

For samples, segmented flags erase multiples of each i starting no earlier than its square, thus preserving primes and removing every composite by its least prime factor. The first divisor search likewise only returns a prime if successful. The sets mix small primes, neighboring exchange candidates, a large prime above n (2147483647, also checkable by trial division), and when found a divisor of the naive floor. The witness is represented by n,P,Q,u; the exact rational gain variable uses m/L times the h ratio before adding the multiplier u to the base (L/Q)P, hence bounds the actual ratio from below. Integer conversion floors the positive scaled surplus. These are regression tests, not proof by sampling. No formal verification or source-to-formal link is claimed. No benchmark gap remains; the exact blocking result does not address the odd-only blocking threshold, and the limiting curve gives no sign conclusion at its zeros.
