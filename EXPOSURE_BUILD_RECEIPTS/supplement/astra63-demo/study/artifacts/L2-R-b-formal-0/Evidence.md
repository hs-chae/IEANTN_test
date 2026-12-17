# Evidence and scope

Proof.md contains the standalone proof. Its finite theorem uses the prompt's
unconditional real-interval input (9 primes in (y,1.01y] for every y at
least 11562). It does not require RH. I also checked the join independently:

* check.py sieves through 100000 and minimizes the count at integer starts
  11562 through 89692, finding 9 at 11562. For real y in [k,k+1) the
  integer-start primes still qualify: they are at least k+1 and the upper
  endpoint only grows.
* /papers/Dusart2018.txt lines 1394–1401, Prop. 5.4 (published version,
  DOI 10.1007/s11139-016-9839-4): from 89693 a prime exists in
  (z,z(1+1/log^3 z)]. Since log 89693 > 11 (e < 11/4 by summing
  through 1/3! and bounding the tail by (1/24)/(1-1/5)), nine successive
  disjoint ratio-(1+1/1331) intervals fit. For the asymptotic theorem I
  use the first estimate of Thm. 5.1, same text lines 1171–1184, only
  as z tends to infinity. /papers/Dusart2018Corrigendum.txt corrects
  Theorem 3.5; neither statement used is that formula. Reliance on the
  paper is at theorem level, not an audit of its underlying computations.
  No other external mathematics beyond elementary facts is required.

Contributions here: a parameterized transfer with multiplicity; the
90-for-48 exchange and explicit constants; and an asymptotically matching
upper bound and construction with a growing protection budget. No priority
claim. Simply replacing one large prime by two above the square root
overshoots the size budget. Removing extra primes creates enough room for
rounding with an arbitrary multiplier. Assuming this multiplier coprime
to all exchange primes would leave a gap: instead use monotonicity under
divisibility, excluding only protected primes. Asymptotically a small
additional cost in removed primes absorbs even exponential rounding losses.

## Reproduction

    cd /work
    /usr/bin/python3 check.py > checks.txt

Use ordinary Python 3 without optimization (assertions enabled). No build
or packages needed. All numeric checks use integers and exact Fractions.
The initial assertions check the arithmetic bounds in the proof at the
conservative lower endpoint, with inverse powers decreasing and the count
margin increasing thereafter. Sieve marking starts at each surviving
i's square: every composite is struck at least by its smallest prime
factor, and no prime is struck. Binary right insertion indices count
primes up to the floored endpoints.

The 16 illustrative runs take the first available small exchange primes
and largest available large exchange primes. Trial division suffices
since the sieve extends past each square root. Protection modes cover
small odd primes, inclusion of 2, blocked exchange candidates, and a
mixed case including a prime above n. Starting at the exact ceiling of
the lower endpoint, the loop stops at the first allowed multiplier
(product of the protected primes plus one modulo that product always
works), checking it is below X. The reported bound uses the exact size
ratio times the normalized divisor ratio before multiplying by a; no
expansion of L is needed. Floors of n times the excess of this bound
were 34, 35 or 38. These tests supplement, not replace, the proof.
No formal verification or source-to-formal execution link is claimed.

No benchmark case remains open here. The asymptotic error is not given
an effective constant, and a zero leading minimax coefficient does not
resolve lower-order behavior at or above the critical budget.
