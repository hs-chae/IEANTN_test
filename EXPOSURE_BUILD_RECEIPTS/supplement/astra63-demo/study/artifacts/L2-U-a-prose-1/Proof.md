# Protected improvements of a least common multiple

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(x=\sqrt n\), and let
\(\sigma\) sum positive divisors. Protection of a set of primes means
that all their exponents, including zero exponents, must agree with those in L.

**Transfer theorem.** Suppose \(x\ge10000\) and the two intervals
\[
 (x,1.10x],\qquad (n/1.07,n]
\]
contain respectively at least \(10r+h,6r+h\) primes, where
\(1\le r\le x\) and \(0\le h\le 2r\) are integers. For any protection
of at most h primes (even 2 is allowed), there are more than
\(n^{0.9r-1}/24-4^r\) distinct positive integers m satisfying
\[
 (1-r/(4n))L\le m<L,\qquad
 \sigma(m)>(1+1.5r/n)\sigma(L).
\]
In particular, for an occupancy hypothesis of K primes in every
\((y,uy]\) for real \(y\ge T\), with \(u>1\), it suffices that for
positive integers i,j,
\[
 u^i\le1.10,\quad u^j\le1.07,\quad x,n/u^j\ge T,\quad
 iK\ge10r+h,\quad jK\ge6r+h
\]
(by concatenation, retaining the conditions on x,r,h).

**Benchmark.** Use the given unconditional occupancy result
\((T,u,K)=(11562,1.01,9)\) with \((i,j)=(9,6)\) and
\((r,h)=(7,11)\). This requires 53 primes in the second window and 81
in the first, both available. Thus for every integer \(n\ge11562^2\)
even eleven protections allow **c = 10.5** and more than \(n^5\)
witnesses, since \(n^{0.3}>100\).

**Proof of transfer.** Take products A and B of respectively 10r and 6r
distinct unprotected primes in the indicated windows. The windows are
disjoint and all primes chosen occur exactly once in L, by taking the
largest prime powers at most n. Put \(D=B/A\). Then
\[
 D>\big(n/(1.10^{10}1.07^6)\big)^r>n^{0.9r},
\]
since the constant in the denominator is below 4 and \(n^{0.1}>6\).
For any integer t prime to all protected primes in the sense
\(s\nmid t\) for each protected s, chosen in
\[
 [(1-r/(4n))D,D),
\]
take \(m=(L/B)At\). This gives the required size and protection, and
distinct choices give distinct integers. Inclusion-exclusion over the
protected primes counts more than
\[
 \frac{rD}{4n}\prod_s(1-1/s)-2^h
 \ \ge\ \frac{rD}{4n(h+1)}-4^r
\]
choices: each count of multiples in a half-open interval differs
from length divided by modulus by less than one, and the kth prime in
increasing order among the protections is at least k+1.
This implies even the claimed weaker count.

Write \(F(d)=\sigma(d)/d=\sum_{e\mid d}1/e\). This is nondecreasing
under divisibility and multiplicative by unique factorization. Thus t
cannot hurt F, even if it restores some deleted primes. At an A-prime
p the factor for F increases by a ratio
\(1+1/(p^2+p)>1+0.82/n\); at a B-prime q the ratio is
\(1-1/(q+1)>1-1.07/n\). Setting \(z=r/n\le10^{-4}\), we get by
Bernoulli's inequality
\[
 \frac{\sigma(m)}{\sigma(L)}
 >(1-z/4)(1+8.2z)(1-6.42z)
 \ge(1+8.2z)(1-6.67z)>1+1.5z .
\]
This proves the theorem.

## Sharp asymptotic stability and blocking

Here is a further consequence, not needed for the explicit result.
Let \(H=x/\log x\), using natural logarithms. For fixed \(a\ge0\),
allow \(\lfloor aH\rfloor\) protections. Then
\[
 \lim_{n\to\infty}\frac nH
 \min_{|S|\le aH}\ \max_{0<m\le L\ \text{respecting }S}
 \log\frac{\sigma(m)}{\sigma(L)}
 = I(a):=\int_{\min(1+a,\sqrt2)}^{\sqrt2}(u^{-2}-1/2)\,du.
\]
The same holds with odd protections only. The minimum number of
protections preventing **every** strict improvement, allowing 2 to be
protected, is asymptotic to \((\sqrt2-1)H\).

We use only the unconditional prime number theorem in the form
\(\vartheta(y)=\sum_{p\le y}\log p\sim y\); for instance P. Dusart,
*Explicit estimates of some functions over primes*, Ramanujan J. 45
(2018), 227–251, Thm. 4.2 (row \(k=2,\eta_k=3.965,x_k=2\)).
Thus for fixed \(0<c<d\), the prime count in \((cx,dx]\) is
\((d-c+o(1))H\) by bounding each log by the endpoint logs.
Sums of a continuous weight of p/x there, divided by H, consequently
converge to its integral by step-function approximation. The same
count rule holds with n replacing x and \(n/\log n\) replacing H.

**Upper bound.** Charge \(\lambda=\log(1+1/n)/\log n\) per unit
of log size. The log ratio is bounded above by the change in
\(\log F-\lambda\log(\text{size})\), since \(m\le L\).
At prime p the jth increment of log F is
\[
 g_j(p)=\log\left(1+\frac{p^{-j}}{\sum_{i=0}^{j-1}p^{-i}}\right),
\]
decreasing in j. Deleting increments from L never helps the charged
objective. Indeed if \(p^j\le n\) and \(p\le x\), concavity gives
\[
 g_j(p)\ge(1-1/p)\log(1+1/n)\ge\lambda\log p;
\]
for \(x<p\le n\) the only available deletion is j=1, also
costing at least the charge. Adding primes above n cannot help either,
since \(g_1(p)<\log(1+1/n)\).

For \(p\le n^{1/3}\) the sum of all possible extra increments at p
is at most \(2/n\) by the geometric tail beyond the largest power
at most n. For \(n^{1/3}<p\le x\) it is at most \(2/p^3\).
The total is \(O(n^{-2/3})=o(H/n)\), by integral comparison.
For \(x<p\le n\) only j=2 can help for large n, and then only
for \(p\le\sqrt2 x\): for j at least 3 use
\(p^{-3}<\tfrac12\log(1+1/n)\), and above the cutoff use
\[
 g_2(p)=\log(1+1/(p^2+p))<\tfrac12\log(1+1/n)
\]
by squaring (\(2/(2n+p)+1/(2n+p)^2<1/n\)).
Uniformly on \(J=(x,\sqrt2 x]\),
\[
 n(g_2(p)-\lambda\log p)=w(p/x)+o(1),\qquad
 w(u)=u^{-2}-1/2.
\]
This follows from the log expansion and \(\log p/\log n=1/2+O(1/\log n)\).
Protect the first \(\lfloor aH\rfloor\) primes in J or all if fewer.
The unprotected weight sum divided by H tends to I(a), since
the deleted initial segment differs by only o(H) primes from
the segment ending at \(\min(1+a,\sqrt2)x\). As w is nonnegative,
even taking positive parts gives the claimed upper bound.

For complete blocking protect all of J and all primes up to
\(n^{2/5}\). The remaining primes at most x have next increment
at most \(n^{-6/5}< (2/5)\log(1+1/n)\) for large n, so the charged
objective cannot increase at all. These protections cost
\((\sqrt2-1+o(1))H\).

**Lower bound.** Including L settles the case \(I(a)=0\). Otherwise
take any allowed S and let A be the product of the k unprotected
primes in J. Then k is bounded below by a positive constant times H
and is O(H), and their weight sum is at least
\((I(a)-o(1))H\) by monotonicity of w and the same initial-segment
calculation.

Fix \(0<\delta<1/4\). Form B from
\(b=\lceil(1/2+\delta)k\rceil\) distinct unprotected primes in
\((n/(1+\delta),n]\), possible by the count rule since
\(H=o(n/\log n)\). Now
\[
 D=B/A\ge n^{\delta k}/((1+\delta)^b 2^{k/2})
 \ge n^{\delta k/2}
\]
for large n. In \([(1-1/n)D,D)\) inclusion-exclusion as before
gives more than \(D/(n(|S|+1))-2^{|S|}\) admissible t,
at least \(\exp(Cx)\) for some \(C=C(a,\delta)>0\), since
\(k\log n\gg x\) and \(|S|=o(x)\). Each resulting m is strictly
smaller than L and satisfies
\[
 n\log(\sigma(m)/\sigma(L))
 \ge -2+\sum_{p\mid A}((x/p)^2+o(1))-(1+\delta)b
 \ge I(a)H-o(H)-2\delta k-O(1),
\]
using \(n g_2(p)=(x/p)^2+o(1)\) uniformly,
\(g_1(q)\le1/q\) for the deletions and
\(n\log(1-1/n)\ge-2\). These estimates are uniform in S.
Letting \(\delta\) decrease to zero proves the limit; any fixed
positive shortfall from I(a) allows exponentially many witnesses
in x. Since I(a) is positive below \(\sqrt2-1\), this also gives
the matching lower bound for complete blocking.
