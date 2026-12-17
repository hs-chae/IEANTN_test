# Evidence and scope

Proof.md contains the proof, including the general transfer, explicit specialization and asymptotic optimality theorem. These arguments (in particular leaving room for an arbitrary integer coprime to both choice pools, and matching a log-size price against a construction under growing protection) are contributions here; no priority claim.

Inputs:

* The granted real-interval occupancy statement, y >= 9968, (y,1.01y], at least seven distinct primes. Taken as given; its sieve and analytic provenance are not needed separately. This is the only nonelementary input for the benchmark.
* For the further asymptotic result only: /papers/Dusart2018.txt, Theorem 4.2 in the 2018 article DOI 10.1007/s11139-016-9839-4, k=2 (e.g. coefficient 3.965 from 2), used only as theta(y)=y+O(y/log^2 y) as y grows. /papers/Dusart2018Corrigendum.txt corrects Theorem 3.5, not the cited statement. No RH.

## Reproduction

Run in /work: python3 test.py (no optimization flags). Pure Python 3 with exact integers and rational arithmetic, no build. Output:

    s, floor(1000 c), count: 4 10444 16485601440
    s, floor(1000 c), count: 5 9783 274760024
    99361024 [2, 3, 9973, 99361007] 16 16
    99361025 [2, 3, 9973, 99361007] 16 16
    100140049 [2, 3, 10009, 100140043] 16 16
    10000000019 [2, 3, 100003, 10000000019] 18 18

bound takes a Fraction b and integer parameters, assuming occupancy; it lower bounds the theorem's c uniformly since E=D C^r B^h x^(2+h-2r) cannot increase, H increases and H <= h in the subtracted term. Thus the exact check even gives 10.44 for four and 9.78 for five.

Remaining lines: n, protected primes, floors of n times the fractional sigma gains for two distinct witnesses. Trial division yields prime factors with repetitions: every smaller divisor has been exhausted so each divisor found is prime; the residual above one after passing its square root is prime. The search takes disjoint pools from the ends specified in the proof. Starting at floor((Q-1)/P) enforces strict size; descending finds a filler by the interval argument. The script checks the actual changed exponents using repeated division of n for initial exponents and the geometric sum formula for local sigma ratios; unchanged factors cancel. It compares reduced size ratios to check distinctness.

Simply allowing an unrestricted filler could violate protection or restore deleted primes and break the multiplicity argument. The finite proof excludes both pools; in the asymptotic lower bound only protection matters because extra factors never hurt normalized sigma. No claim of formal verification or source-to-formal execution; the proof does not require the tests. No optimal finite constant or lower-order asymptotic at the vanishing threshold is claimed.
