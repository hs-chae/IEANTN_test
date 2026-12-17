# Protected improvements to the divisor sum of an LCM

Write \(L=\mathrm{lcm}(1,\ldots,n)\), \(x=\sqrt n\), and use natural logarithms.
For a finite set \(S\) of primes call a positive integer \(m<L\) admissible if
\(v_s(m)=v_s(L)\) for every \(s\in S\). We allow 2 and primes exceeding \(n\).
All results below are unconditional.

## Exchange theorem

Let \(1<B,D\), \(BD\le x\), \(h\ge |S|\) an integer. Suppose
\((x,Bx]\) and \((n/D,n]\) contain at least \(a+h,d+h\) primes respectively
for nonnegative integers \(a,d\). Put
\[
 R_0=n^{d-a/2}/(D^d B^a),\qquad
 C=\frac a{B^2+B/x+1/n}-dD-2.
\]
If \(R_0\ge n4^h\), at least \(\lfloor R_0/(n4^h)\rfloor\) distinct admissible integers satisfy
\[
 \sigma(m)/\sigma(L)>\exp(C/n)\ge 1+C/n.
\]
In particular an occupancy input of \(K\) primes in \((y,ry]\) for every \(y\ge T\), \(r>1\), supplies the hypotheses on counts whenever
\(x,n/D\ge T\), \(B=r^i,D=r^j\), \(iK\ge a+h,jK\ge d+h\) for positive integers \(i,j\), by disjoint subdivision.

Indeed, choose disjoint sets \(P,Q\) of respectively \(a,d\) primes outside \(S\) in the indicated intervals. All have exponent one in \(L\).
Let \(R=\prod_{q\in Q}q/\prod_{p\in P}p\ge R_0\).
Take integers \(b\) coprime to all of \(S\) in
\([R(1-1/n),R)\). Every half-open interval of length \(4^h\) contains such an integer:
by inclusion-exclusion the count differs from
\(4^h\prod_{s\in S}(1-1/s)\ge 2^h\)
by less than \(2^{|S|}\), since each multiple count has error less than one.
Thus there are at least the stated number of choices, and \(m=b(L/R)\) is admissible and distinct for each.

Put \(F(k)=\sigma(k)/k\). Factoring the sum of reciprocal divisors shows that \(F\) is multiplicative on coprime arguments, nondecreasing under divisibility and has logarithmic increment at the \(j\)-th copy of a prime \(p\)
\[
 u_j(p)=\log\left(1+\frac1{p+\cdots+p^j}\right),
 \qquad \frac1{1+p+\cdots+p^j}\le u_j(p)\le p^{-j},
\]
by integration of \(1/t\). Consequently
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(1-1/n)+\sum_P u_2(p)-\sum_Q u_1(q)> C/n,
\]
using \(\log(1-1/n)>-2/n\) for \(n\ge2\). This proves the theorem.

## Benchmark from occupancy alone

For \(x\ge11562\), take \(r=1.01,K=9,T=11562\) as given,
\(i=7,j=5,h=6,a=56,d=30\). Then \(B<1.08,D<1.06\);
both count conditions hold and \(BD<x,n/D\ge T\).
We have \(B^2+B/x+1/n<1.17\) and
\(D^{30}B^{56}<1.06^{30}1.08^{56}<1000\).
Hence \(C>56/1.17-31.8-2>14\) and the multiplicity is at least
\(\lfloor n/4096000\rfloor\ge32\).
In fact **c = 15 with multiplicity 148** works, even if 2 may be protected.
For clarity the sharper rational comparisons (direct multiplication) are
\[
 (1.01)^{14}+(1.01)^7/11562+1/11562^2<1.15,\qquad
 56/1.15-30(1.01)^5-2>15,\qquad
 11562^2>148\cdot4096\cdot(1.01)^{542},
\]
where \(542=5\cdot30+7\cdot56\).

## Growing protection and gain

For the next results we use P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, doi:10.1007/s11139-016-9839-4, Corollary 5.3, (5.5):
for real \(z\ge5393\),
\[
 z/(\log z-1)\le\pi(z)\le z/(\log z-1.112).
\]
The upper bound is stated for \(z>e^{1.112}\).

For every \(x\ge11562\) set
\[
 d=\lfloor x/(26\log x)\rfloor,\quad h=\lfloor d/4\rfloor .
\]
For at most \(h\) protected primes one can take **c = 0.30d** with multiplicity at least \(2^d\).

Indeed, for \(z\ge11562\), \(t=\log z>9\), the number in \((z,1.1z]\) is at least
\[
 z\left(\frac{1.1}{t-.9}-\frac1{t-1.112}\right)\ge .08 z/t
\]
since \(\log 1.1<.1\) and \(.02t^2-.16224t-.080064>0\) for \(t\ge9\).
Apply this with \(z=x,n/1.1\); as \(z/\log z\) increases, each interval contains at least \(2.08d\) primes.
Use \(B=D=1.1, a=\lfloor1.8d\rfloor\). Then \(d\ge44\)
(using \(9<\log11562<10\), e.g. from \(2.7<e<2.72\) by its series).
Thus
\[
 C>(1.8d-1)/1.22-1.1d-2>.30d.
\]
Also
\[
 \log\frac{R_0}{n4^h}\ge (.1d-1)\log n-2.8d\log1.1-(d/4)\log4
 > (1.8-.28-.35)d-18>d\log 2,
\]
since \(\log2<.7\) by the exponential series. The exchange theorem applies.

## Sharp asymptotic stability law

Let \(M=x/\log n\). For each fixed \(A\ge0\), uniformly for \(|S|\le AM\),
the maximum \(G(n,S)\) of \(\sigma(m)/\sigma(L)-1\) over admissible integers
(existence for large \(n\) follows below) satisfies
\[
 \frac nM G(n,S)
 =\frac1M\sum_{\substack{x<p\le\sqrt2 x\\ p\notin S}}
 w(p/x)+o(1),\qquad w(t)=t^{-2}-1/2 .
\]
In particular, putting \(b=\min(1+A/2,\sqrt2)\),
\[
 \lim_{n\to\infty}\frac nM\min_{|S|\le AM}G(n,S)
 =2/b+b-2\sqrt2 .
\]
The same limit holds for odd-only protection. Thus the optimal leading constant for bounded protection is \(3-2\sqrt2\), on the scale \(1/(\sqrt n\log n)\).

**Upper bound.** Charge each prime copy \(\lambda\log p\), where
\(\lambda=(1-1/x)/(n\log n)\).
For any admissible integer,
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 =(1+\lambda)\log(m/L)+
 \sum_{p,j\ge1}\big({\bf1}_{p^j\mid m}-{\bf1}_{p^j\le n}\big)
 (u_j(p)-\lambda\log p),
\]
where \(p\) ranges over primes. Every copy in \(L\) has nonnegative net value:
\(u_j(p)\ge (1-1/p)/p^j\ge(1-1/p)/n\).
For \(p\le x\) the charge is at most \(1/(2n)\); for \(x<p\le n\) it is at most \((1-1/x)/n\).
So we need only sum positive net values for \(p^j>n,p\notin S\).

For \(j=1\) these require \(n<p<n/(1-1/x)\), and each is at most \(1/(nx)\), giving \(O(1/n)\) even counting integers.
For \(j\ge3\) the total is \(O(n^{-2/3})\):
for each \(p\le n^{1/3}\) the geometric tail beyond \(n\) is at most \(2/n\), and for larger primes sum \(2/p^3\) by integral comparison.
For \(j=2\) positive terms require \(x<p<2x\) for large \(n\), since the charge is at least \((1-1/x)/(2n)\). Throughout this interval
\[
 n(u_2(p)-\lambda\log p)=w(p/x)+O(1/\log n).
\]
This follows directly from the two bounds on \(u_2\).
There are \(O(M)\) such primes by (5.5); taking positive parts changes errors by no more than their absolute values. This gives the claimed upper bound for the scaled log ratio.

**Attainment to first order.** Take for \(P\) all primes in the displayed sum, \(a=|P|=O(M)\).
With \(\delta=1/\sqrt{\log n}\), take
\(d=\lceil a/2+\delta M\rceil\) unprotected primes \(Q\) in \(((1-\delta)n,n]\).
Indeed (5.5) gives \(\pi(z)=z/\log z+O(z/\log^2 z)\), so by subtraction this interval has \((1+o(1))\delta n/\log n\) primes, much more than \((A+1)M+a\).
Form \(R\) as before. Uniformly,
\[
 \log R\ge (d-a/2)\log n+d\log(1-\delta)-a\log\sqrt2
 \ge M\sqrt{\log n}-O(M)>\log n+|S|\log4
\]
eventually. The same rounding construction therefore works. Its actual log gain times \(n\) is at least
\[
 -2+\sum_P ((x/p)^2+O(1/x))-d/(1-\delta)
 =\sum_P w(p/x)+o(M).
\]
This also covers empty \(P\). Together the estimates prove the formula for the maximal log ratio; exponentiating gives the stated one since \(M/n\to0\) and the scaled sums are bounded.

Finally the worst protection in the leading term deletes the first
\(\lfloor AM\rfloor\) primes in the sum, or all if fewer, since the weights decrease.
For fixed \(1\le u<v\le\sqrt2\), (5.5) gives
\((\pi(vx)-\pi(ux))/M\to2(v-u)\).
Thus deleting instead through \(bx\) changes the number deleted by \(o(M)\), hence the normalized sum by \(o(1)\).
By upper and lower Riemann sums on fixed partitions followed by mesh tending to zero, the remainder tends to
\(2\int_b^{\sqrt2} w(t)\,dt=2/b+b-2\sqrt2\).
Uniformity permits minimization (for fixed \(n\) primes above \(L\) have no effect), proving the limit.
