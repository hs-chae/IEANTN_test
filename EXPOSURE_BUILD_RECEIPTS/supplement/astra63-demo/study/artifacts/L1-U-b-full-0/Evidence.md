# Evidence and scope

* Input: exactly the problem's granted unconditional assertion for every real
  y >= 9968 with open left, closed right, ratio 101/100 and count seven.
  Its sieve and Dusart provenance are not independent dependencies: no
  claim here to reverify that join. No outside paper is needed. Checked
  /papers/catalogue.json for context only.
* Background inspected: /network/GUID.md, /network/Solutions/Lcm.v1/Solution.lean
  and especially /network/Solutions/Lcm.v2/{Solution,LcmDev}.lean (Tao;
  Criterion, Criterion.m, Criterion.M, Criterion.σnorm_M_ge_σnorm_L'_mul,
  L_not_HA_of_ge). The structural starting point there is a three-for-three
  exchange with fixed factor four, floor multiplier and normalized sigma.
  No formal theorem or prime-gap hypothesis imported. Other solution headers
  including Lcm.v4 were screened only; no conditional material used.
* New here relative to that comparison: variable bands with shared exclusion
  budget, arbitrary small-prime multiplier, coprime interval rounding with
  multiplicity and a positive quantitative surplus. A lone floor multiplier
  can reintroduce a protected prime; merely avoiding it in the exchange
  lists is insufficient. The half-open block handles this and even integral
  endpoints. Using six pairs instead of three pays for both a large multiplier
  and a long block. In the growing-protection corollary no square-root primes
  are needed: small-prime gains eventually cover a fixed removal cost.
  No novelty priority claim.

## Reproduction and interpretation

From /work run (no build, no third-party packages):

    /usr/bin/python3 exchange.py

Tested on Python 3.10.12, assertions enabled. Exact integers and Fraction;
trial division through isqrt suffices by the smaller-factor bound. The
constants routine checks all protected subsets of size <=4 among primes
through 37 (larger primes cannot affect B), plus rational inequalities.
The combined scaled exchange loss bound printed is
3069977875551/12965925964600. This is an audit, not a needed oracle.

For input n,S as specified (caller guarantees prime set), exchange gives
a compact representation of witnesses, not expanded integers. It takes
the six lowest and six highest available primes in the two band unions.
The endpoints are floored exactly (flooring before integer square root
does not change the resulting floor). Greedy selection can only improve
on the proof's band indices: every prefix contains at least its guaranteed
capacity. The range starts at ceil(Z)-H and stops before ceil(Z).
Apply survivors(ts,S) to that range, and use each output as t in the
displayed construction. Thus correctness follows from the proof; runtime
may be impractical for large n. The test routine checks the worst size
ratio in the block and multiplies exact F changes from the selected prime
powers before t, computing each original maximal prime power by a loop;
the resulting lower bound applies to every survivor, without factoring t.

All assertions passed. At 99361024 the six tests in script order counted
987, 410, 226, 987, 987, 494 survivors out of 987, including protection
of four would-be insertions, four would-be removals, and a mixed set
with a prime above n. At 134217728 and 100000000 the counts were 751/1801
and 229/1000. These tests are ordinary computational evidence only,
not formal or source-first verification. No unresolved benchmark step;
the growing-protection extension is eventual, without a numerical cutoff,
and no optimality of constants or multiplicity is asserted.
