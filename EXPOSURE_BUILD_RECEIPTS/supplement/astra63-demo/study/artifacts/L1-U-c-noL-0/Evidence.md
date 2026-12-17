# Evidence and scope

Proof.md gives the full mathematical argument. Inputs:

* The assigned occupancy theorem as stated (including the real endpoints) is accepted outright. Its reported analytic source is Dusart, Ramanujan J. 45 (2018), Prop. 5.4, /papers/Dusart2018.txt, lines 1394 ff. We do not need to reconstruct that deduction. For the growing-budget extension only, we invoke the same paper's Cor. 5.2 (5.3), lines 1291–1315, with relative corrections 1/log t and 1.2762/log t for t >= 599. /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5, not a replacement for these statements.
* Background: /network/IEANTN/Nodes/Lcm/v1/Conclusions.lean and its v2 counterpart describe Tao's use of primes near sqrt(n) and n and abstracting prime intervals. Used as motivation, not proof or compiled dependencies. No conditional estimates used.
* Contributions here: unbalanced multiple bands with explicit transfer and multiplicities; protected rounding by interval inclusion-exclusion; a matching priced upper bound and uniform asymptotic with adversarial budget. These are derivations here, not claims of literature priority. A direct nearest-integer rounding could change protected valuations. Requiring a whole coprime choice interval repairs that; the excess removal degree pays for it. Equal numbers of additions and removals by themselves give a nonpositive A-B estimate. For growing budgets the exponential counting error matters, hence the extra M/sqrt(log n) removals.

## Reproduce

    cd /work
    /usr/bin/python3 check.py

No build or dependencies outside standard Python. Ordinary computational evidence, not formal verification. All tests use integers and exact fractions. The proof is independent of test runs.

* transfer checks the displayed hypotheses and bounds, dividing the count by n^(b-a/2-1) and charging the largest normalized error at T². Floors of 10^6 C and 10^12 times this conservative count coefficient were 10408129 and 1206904. With K reduced to 6 and r to 12, otherwise unchanged, they were 10408129 and 2324238.
* The sieve marks multiples starting at each prime square through 100000; every composite has a prime factor at most its square root. At each integer y from 9968 through 89693, binary search skips primes <= y and takes the seventh following prime p. Minimum 101y-100p was 68 at 9968 (at 9967 it was -33). Between integers the list above the left endpoint stays fixed while the upper endpoint increases.
* For five n, sample constructs pools by sieve and trial division (all needed trial primes <=100000), then tests exclusions concentrated in either pool, small primes, mixed, and four odd primes. It decrements from the largest integer strictly below Q/P until protected divisors are absent and checks size and the exact product lower bound, without expanding L. Minimum over the five sets of the floored n-scaled excess lower bound was 21 for 99361024, 99361025, 100000000 and 123456789; 24 for 999999937.

No benchmark gap remains. The asymptotic does not resolve the sign at lower orders when the leading minimax coefficient vanishes; no optimal finite constants claimed.
