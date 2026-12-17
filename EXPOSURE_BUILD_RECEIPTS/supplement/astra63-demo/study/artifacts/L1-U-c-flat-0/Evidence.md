# Evidence and scope

## Inputs and attribution

* Sole non-elementary premise: the problem's granted theorem, seven distinct primes in (y,1.01y] for every real y >= 9968. I use the statement directly. Its supplied provenance is sieving through 100000 and Dusart (2018), Proposition 5.4 from 89693; no appeal to a separate version of Dusart or to conditional bounds. The finite part is also tested independently below.
* Method credit: T. Tao's three-prime construction as described in /network/IEANTN/Nodes/Lcm/v1/Conclusions.lean and /network/Solutions/Lcm.v1/{Solution,LcmDev}.lean (especially Criterion, Criterion.m, the remainder and normalized sigma comparison). This inspired the product exchange with integer filler; no library theorem or build status is assumed. Also consulted /network/IEANTN/Nodes/Lcm/v2/Conclusions.lean for context on varying the gap threshold. No paper from /papers is a proof dependency.
* New here: use asymmetric counts to create a large interval of fillers while still gaining more than the loss, rank bounds after deletions, avoidance inside the interval, explicit local density and gain, and simultaneous real-power conclusions. No priority claim.

Two pitfalls: simply choosing exchange primes outside S leaves the integer filler uncontrolled. Also an imposed factor 4 cannot protect 2. We instead select the filler in a whole block and do not need a gain at 2. The filler need not be coprime to the exchange primes: only divisibility monotonicity is used, not multiplicativity across overlapping factors. The ceiling condition need not be feasible for large k; the inclusion-exclusion alternative handles that case subject to the other size requirements.

## Checks

In the supplied environment:
    
    cd /work
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean
    /usr/bin/python3 test.py

Lean 4.34.0-rc2: success, each of Stability.compress, sigma_margin, family_margin and constants printed exactly [propext, Classical.choice, Quot.sound] as dependencies. The first theorem takes lists of nonnegative gains and losses in [0,1] (upper restriction only on losses), bounds on their sums and a strict size comparison. Use gains p^(-2a)/(1+p^(-a)), losses 1-1/(1+q^(-a)), y=(m/L)^a, w=(1-d)^a. The other lemmas certify the two final polynomial margins and rational band comparisons. This is partial formalization: selection, valuation, arithmetic-function identities and application of the estimates remain hand proofs.

Python output:

    finite occupancy OK
    99361024 OK
    99460729 OK
    100000007 OK

The script uses exact integers and fractions. Sieve strikes multiples from each prime square through 101000 (every composite has a prime divisor at most its square root). Testing the seventh successor at 9968 and at each prime up to 100000 covers every intermediate real lower endpoint because the successor is unchanged while the upper endpoint increases. For examples it finds lower primes by the sieve and upper primes by trial division up to their square roots. It tests the first block of 60 filler choices at three subdivision locations counted from the right, against small, lower-band, upper-band and mixed protected sets. It checks exact ratio placement and the normalized-product lower bound times the size factor at exponent 1, also 2 in the narrow region. No huge L needs to be expanded. These are reproducibility checks, not source verification or premises of the proof. No benchmark case remains open here; constants not optimized.
