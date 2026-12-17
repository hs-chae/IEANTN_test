# Protected improvements of an initial-segment LCM

Write \(u=\log n\) (natural logs), \(x=\sqrt n\),
\(L=\operatorname{lcm}(1,\dots,n)\), and let \(\sigma\) sum positive divisors.

**Transfer theorem.** Suppose \(n\) is an integer at least \(9968^2\), and
\(S\) is a set of at most \(.1x\) odd primes. Suppose an integer \(k\) satisfies
\[
  3.25u-1\le k\le4u,\qquad k>3.65u-9.
\]
Suppose there are \(2k\) distinct primes \(p_i\notin S\) in \((x,2x]\), with
\[
 B=\sum_i\log(p_i/x)\le .206k,\qquad
 B+.073(k+1)+1.2\le u.                         \tag{1}
\]
Then for each such unordered choice there are at least \(\lceil .06n/u\rceil\)
different integers \(0<m<L\) preserving all valuations in \(S\) and satisfying
\[
 \sigma(m)>(1+u/(4n))\sigma(L).
\]
Different choices give disjoint families. In particular, given occupancy
\(K\) in \((y,ry]\) for every real \(y\ge T\), with \(K\) a positive integer,
\(r>1\) and \(x\ge T\), it suffices to test (1) with
\[
 B_*=(\log r)\sum_{i=1}^{2k}\left\lceil(i+|S|)/K\right\rceil
\]
in place of \(B\), and to require
\(r^{\lceil(2k+|S|)/K\rceil}\le2\).
Indeed consecutive disjoint geometric intervals give these bounds for
the first \(2k\) eligible primes.

**Supply of large primes.** We use P. Dusart, *Explicit estimates of some
functions over primes*, Ramanujan J. 45 (2018), 227–251,
doi:10.1007/s11139-016-9839-4, Corollary 5.2 (5.4):
for \(z\ge88789\), writing \(v=\log z\),
\[
 F(z)=z(1/v+1/v^2+2/v^3)\le\pi(z)\le F(z)+.53816z/v^3.
\]
On \([.8n,n]\), \(F'=(1-6/v^3)/v>.998/u\), and the error
is below \(.0017n/u\) since \(u>18.4\) and \(v\ge u-.224\).
Thus after discarding \(S\) and up to \(10u+20\) further primes, there
remain at least \(.067n/u\) primes in \((.93n,n]\), and every interval
of log length .003 inside \([.8n,n]\) still contains a prime
(left open, right closed). Indeed the respective ordinary lengths are
at least \(.07n,.0024n\); the discarded count is below \(.0005n/u\)
since \((.1x+10u+20)u/n\) decreases and is already smaller at \(u=18.4\).

**Constructing a fine mesh.** We construct disjoint pairs of unprotected
large primes. A pair affords a choice of one prime to remove from \(L\);
its step is the positive difference of the two logs. Starting with
\(w=1.2u/n\), we may append any step at most \(w\), increasing \(w\)
by that step. Throughout, successive distinct subset sums from zero
to the total have gaps at most \(1.2u/n\). Indeed each update takes
the union with a translate, and the translated first point is at most
\(1.2u/n\) beyond the old last point.

Reserve six disjoint pairs first. In coordinates \(\log(q/n)\)
choose upper members in \((-.003,0]\), lower members in
\(( -a,-a+.003]\) for
\(a=.059,.109,.199,.199,.199,.199\), respectively.
The supply estimate permits this. Once \(w\ge.06\), they can be
appended in order, since the steps are between \(a-.006\) and \(a\).
Their total alone exceeds \(\log 2\).

To reach .06 use only unreserved primes of \((.93n,n]\) outside \(S\).
At each stage take a remaining pair of **largest** step at most \(w\),
and remove both from consideration. The initial width guarantees availability through
\(k-6\) iterations if needed: the remaining log span is less than .073
and there are at least \(.067n/u\) points, so some gap is below
\(1.2u/n\).

Stop upon reaching .06 or after \(k-6\) iterations. Freeze the set
\(A\) of remaining log coordinates at this time. Their differences
include a positive value at most the initial width, and a value
greater than .06 (use the two extreme .003 intervals of the pool).
Consecutive positive differences in increasing order are at most
.003 apart, since already the distances from the minimum to all
other points have this property, including the gap from zero.

Call a step good if it is at least half the current width.
There are fewer than
\[
 1+\log(.06n/(1.2u))/\log(1.5)<1+2.47(u-5.72)
\]
good steps, by multiplicative growth. For each other step let
\(d\le w<b\) be consecutive positive differences of \(A\).
Since \(A\) was available at this iteration, the step is at least
\(d\), so \(2d<w<b\), hence \(b<.006\). For a fixed such gap
there are fewer than \(b/d-1\) such iterations: their starting
widths lie in \((2d,b)\) and increase by at least \(d\).

To sum this cost put \(f(t)\) equal to the length of the union
of \([a,a+t]\) over \(a\in A\). For each gap in question split
the sorted points at consecutive spacings greater than \(d\).
Each resulting block has diameter at most \(d\), since first
crossing that distance from its first point would give a difference
in \((d,2d]\). Separations between blocks are at least \(b\).
A block of diameter \(h\) therefore contributes \(h+t\) at both
\(t=d,b\), giving
\[
 f(b)/f(d)\ge (1+b/d)/2.
\]
The gaps have disjoint interiors and \(d\ge2/n\) by oddness
and the mean value theorem. Thus the product of these lower bounds
over distinct gaps used is at most
\[
 f(.006)/f(2/n)\le .079/(2\cdot .067/u)<.59u.
\]
Since a product of factors \(1+z\) with \(z\ge0\) dominates one
plus the sum of the increments, the number of non-good steps is
less than \(1.18u-2\). Including the six reserved pairs the count
is below \(3.65u-9\), hence below \(k\). This proves the cap
could not have stopped the process and the mesh is obtained.

**Balancing and gain.** Pad to exactly \(k+1\) removals by using
single unused eligible primes from the .93 pool. Leave one such
slot variable, giving at least \(\lceil .06n/u\rceil\) choices by
the supply estimate. Fix that choice. Let \(D_0\) be the product
removed using lower members throughout and \(P=\prod_i p_i\).
Then
\[
 \log(D_0/P)\ge u-B-.073(k+1)-1.2\ge0
\]
by the six reserved lower bounds. Take the smallest nonnegative
integer \(j\) with \(2^jP\ge D_0\). The log excess is in
\([0,\log2)\); take the next strictly larger subset sum and switch
the corresponding pairs. The resulting product \(D\) gives an integer
\(m=L2^jP/D\) with \(-1.2u/n\le\log(m/L)<0\).
All affected odd primes originally have exponent one and avoid
\(S\); the two size ranges are disjoint. The raised primes and
the variable removal are recoverable from the valuations (fix the
pairs and other padding independently of that variable).

By factoring the divisor sum into geometric sums, the ratio
\(\sigma(m)/m\) relative to \(\sigma(L)/L\) gains a factor
\(1+1/(p_i^2+p_i)\) at each raised odd prime, loses a factor
\(1+1/q\) at each removal \(q\), and does not decrease at 2.
Each log gain times \(n\) is at least
\[
 n/(p_i^2+p_i+1)\ge 1-2\log(p_i/x)-.001
\]
by \(e^{-t}\ge1-t\) and \(x\ge9968\). The scaled log losses sum
to at most \(1.076(k+1)+6(1.25-1.076)\).
Consequently
\[
 n\log(\sigma(m)/\sigma(L))\ge .510k-2.12-1.2u>u/4
\]
by the lower bound on \(k\). Exponentiating proves the theorem.

**Applications.** For \(18.4<u<20\) in the stated domain take
\(k=\lfloor3.25u\rfloor\), which meets both step constraints.
Use the granted unconditional occupancy with \(T=9968,K=7,r=1.01\)
and at most four exclusions. For \(k=59,60,61,62,63,64\)
the bounds on \(B_*\) using .01 for the log and four exclusions
are respectively
\[
 11.21,11.57,11.93,12.31,12.69,13.07.
\]
Each is at most \(.206k\), and after adding \(.073(k+1)+1.2\)
is at most \(k/3.25\). The largest interval index is 19.

For \(u\ge20\) put \(v=u/2\) and \(k=\lceil3.7u\rceil\le3.75u\).
We can now protect **any** \(\lfloor .002x/v\rfloor\) odd primes
or fewer (this allowance starts above four). Indeed by Dusart,
same paper, Corollary 5.3 (5.5),
\[
 G(z)=z/(\log z-1)\le\pi(z)\le z/(\log z-1.112)
 \qquad(z\ge5393).
\]
On \([x,1.088x]\), \(G'(z)=(1-1/(\log z-1)^2)/\log z>.97/v\)
since \(v\ge10\). At \(x\) the upper bound exceeds \(G(x)\)
by less than \(.0141x/v\), since
\(.112v/((v-1)(v-1.112))\) decreases for \(v\ge10\).
Thus more than \(.069x/v\) eligible primes lie in \((x,1.088x]\).
This exceeds \(15v\ge2k\) by monotonicity of \(e^v/v^2\)
and \(e^{10}>22000\). Any \(2k\) of them give \(B\le .176k\)
and \(.249k+1.273\le u\), as needed. In particular the multiplicity
bound can here be multiplied by
\(\binom{\lceil .069x/v\rceil}{2k}\).

This proves the benchmark with \(c=4.6\) since \(u>18.4\).
All arguments are unconditional; no Riemann hypothesis is used.
