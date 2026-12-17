# Protected improvements of an LCM

Write \(L=L_n=\operatorname{lcm}(1,\ldots,n)\), \(x=\sqrt n\), and use natural
logarithms. Allow \(S\) to contain **any** primes, even 2. A witness is a
positive integer \(m<L\) with \(v_s(m)=v_s(L)\) for all \(s\in S\).

**Result.** For \(x\ge9968\), put
\[
 H=\left\lfloor x/(600\log x)\right\rfloor .
\]
Then \(H\ge1\), and for \(|S|\le4H\) there are at least
\((n/3200)^H\) distinct witnesses with
\[
 m\ge(1-1/n)L,\qquad
 \sigma(m)>(1+4H/n)\sigma(L).
\]
The case with \(H\) replaced by 1 throughout requires only the given
occupancy theorem. Moreover, writing \(M(n,S)\) for the largest ratio
\(\sigma(m)/\sigma(L)\) among witnesses, we have, as \(n\to\infty\),
\[
 M(n,S)=1+\frac{3/2-\sqrt2+o(1)}{x\log x}
 \qquad (|S|=o(x/\log x)).
\]
Here and below \(n\) is integral; the asymptotic holds along every such
sequence of sets, with no bound on their elements.

## A transfer theorem

Suppose \(n>1,\ 1<U<x,\ k=|S|\). Suppose there are at least \(a+k,b+k\)
primes respectively in
\[
 (x,Ux],\qquad (n/U,n],
\]
where \(a,b\) are positive integers and \(Ux\le n/U\).
For \(0<d<1\), there are at least
\[
 d\,n^{b-a/2}U^{-a-b}2^{-k}-2^k
\]
distinct witnesses \(m\ge(1-d)L\) each satisfying
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 >
 \log(1-d)+\frac{a}{U^2n+Ux+1}-\frac{bU}{n}.
\]
The two prime counts can for instance be supplied by any occupancy
input giving \(K\) primes in \((y,Ry]\) for every \(y\ge T\), \(R>1\):
take \(U=R^j\) for a positive integer \(j\), \(x\ge T\),
and \(\max(a,b)+k\le jK\). Indeed, each interval splits into \(j\)
disjoint intervals of ratio \(R\), all starting at or above \(T\).

To prove this, choose \(a,b\) primes outside \(S\) in the respective
intervals and let \(A,B\) be their respective products. Every chosen
prime has exponent one in \(L\), since its square exceeds \(n\) and
\(v_p(L)\) is the largest exponent with \(p^{v_p(L)}\le n\).
Put \(Q=B/A>n^{b-a/2}U^{-a-b}\). For every integer
\[
 (1-d)Q\le t<Q,\qquad s\nmid t\quad(s\in S),
\]
use \(m=(L/B)At\). These are distinct witnesses in the asserted range.
In an interval of this form the count of multiples of any integer \(h>0\)
differs from \(dQ/h\) by less than one, by subtracting ceilings.
Inclusion-exclusion thus gives at least
\(dQ\prod_{s\in S}(1-1/s)-2^k\) choices, proving the count.

Write \(F(r)=\sigma(r)/r=\sum_{h\mid r}1/h\), increasing weakly
under divisibility. By unique factorization it is the product of
\(\sum_{i=0}^{v_p(r)}p^{-i}\) over primes. Consequently
\[
 \frac{\sigma(m)}{\sigma(L)}
 \ge (1-d)\frac{F((L/B)A)}{F(L)}
 =(1-d)\prod_{p\mid A}\left(1+\frac1{p(p+1)}\right)
 \prod_{q\mid B}(1+1/q)^{-1},
\]
with products over primes. No coprimality of \(t\) with \(L,A,B\)
is needed. The log estimate follows from
\(z/(1+z)\le\log(1+z)\le z\) for \(z\ge0\), by integration.

## Explicit application

For any positive integer \(h\) use \(U=1.1,\ a=30h,\ b=17h,\ k\le4h,\ d=1/n\).
It suffices to have \(34h,21h\) primes in the two intervals.
For \(h=1\), the assigned theorem gives at least seven primes
in \((y,1.01y]\) for every real \(y\ge9968\). Five consecutive steps
from each left endpoint give 35 in each since \(1.01^5<1.1\).

For \(h=H\) use the unconditional bounds of P. Dusart, *Explicit estimates
of some functions over primes*, Ramanujan J. **45** (2018), 227–251,
Corollary 5.3 (5.5), p. 242:
\[
 \pi(y)\ge y/(\log y-1)\quad(y\ge5393),\qquad
 \pi(y)\le y/(\log y-1.112)\quad(y>e^{1.112}).
\]
In fact for \(y\ge9968,\ l=\log y>9\),
\[
 \pi(1.1y)-\pi(y)\ge y\left(\frac{1.1}{l-0.9}
             -\frac1{l-1.112}\right)>.06y/l ,
\]
since the combined numerator is \(0.1l-0.3232>.06l\)
and the denominator is less than \(l^2\).
Use this at \(x,n/U\), noting \(y/\log y\) increases there
and \(\log9968<10\). Thus each count exceeds \(36H\).

Since \(1.21n+1.1x+1<1.22n\) and
\(\log(1-1/n)\ge-1/(n-1)>-1.01/n\), the log gain exceeds
\[
 (30\cdot .81h-17\cdot1.1h-1.01)/n>4h/n .
\]
Exponentiating gives the claim. Since \(1.1^{47}<100\), the count exceeds
\[
 n^{2h-1}/1600^h-16^h\ge(n/3200)^h,
\]
using \(n\ge51200\).

## Sharp asymptotic

The cited bounds give \(\pi(y)\sim y/\log y\). Hence for any fixed
\(C>1\) and continuous \(f\) on \([1,C]\),
\[
 \frac{\log x}{x}\sum_{x<p\le Cx}f(p/x)\longrightarrow\int_1^C f(u)\,du.
\]
Indeed the scaled prime counts on each fixed subinterval \((v,w]\)
converge to \(w-v\); bound the sums by upper and lower partition sums
and let the mesh tend to zero.

For the upper bound charge each increment to exponent \(i\ge1\) of \(p\)
a price \(\lambda\log p\), with
\(\lambda=\log(1+1/n)/\log n\). Its contribution to \(\log F\) is
\[
 D(p,i)=\log\left(1+\frac{p^{-i}}{1+p^{-1}+\cdots+p^{-(i-1)}}\right).
\]
Every increment present in \(L\) pays its price: for \(i=1\)
this follows from \(p\le n\); for \(i\ge2\) the denominator is at most
2 and \(p\le x\), so \(D\ge\log(1+1/(2n))\ge\lambda\log p\).
For \(p>n\) all increments are below price. Thus for \(m<L\),
since \(\log(m/L)<0\), the log sigma ratio is at most the increase
in \(\log F(r)-\lambda\log r\) from \(L\) to \(m\), in turn at most
the sum of positive surpluses on increments absent from \(L\).

For \(p\le n^{1/3}\) all absent increments together per prime contribute
at most \(2/n\), by \(D\le p^{-i}\) and geometric summation.
For \(n^{1/3}<p\le n\) the terms \(i\ge3\) total at most
\(\sum_{j>n^{1/3}}2j^{-3}=O(n^{-2/3})\) by integral comparison.
Both errors are \(o(1/(x\log x))\).
Only \(i=2,\ x<p\le n\) remains. For \(p>2x\) there is no surplus
since \(D\le1/(4n)\) and the price is at least \(1/(2(n+1))\).
Uniformly on \(x<p\le2x\),
\[
 n(D(p,2)-\lambda\log p)=(p/x)^{-2}-1/2+o(1)
\]
by the elementary log bounds above and \(\log p=\log x+O(1)\).
In fact define
\[
 W=\sum_{\substack{x<p\le\sqrt2 x\\p\notin S}}
 ((p/x)^{-2}-1/2).
\]
We claim the stronger profile formula
\[
 n\log M(n,S)=W+o(x/\log x)\qquad(k=o(x)).
\]
In the upper bound omit protected primes, whose increments cannot
change. Taking positive parts preserves the uniform error bound, and
there are \(O(x/\log x)\) primes in the interval of approximation.
This proves the upper half.

For the reverse, let \(A\) be the product over exactly the \(a\)
primes in the sum for \(W\), possibly none. Fix \(0<\epsilon<1/4\).
Take
\[
 b=\left\lceil a/2+3(a+k)/\log n+2\right\rceil
\]
primes outside \(S\) in \((n/(1+\epsilon),n]\) for \(B\).
There are enough eventually, since the interval contains
\(\sim \epsilon n/((1+\epsilon)\log n)\) primes before exclusions,
and \(b=a/2+o(x/\log x)\). With \(Q=B/A\),
\[
 \log Q\ge (b-a/2)\log n-a\log\sqrt2-b\log(1+\epsilon)
 >\log n+k\log4
\]
for large \(n\), using \(b\le a+k+3\).
Thus the multiplier count in the transfer proof with \(d=1/n\)
is positive, including when \(A=1\); here we use the chosen primes
directly, without needing extra primes to compensate for exclusions.
The product estimate gives
\[
 n\log M\ge -n/(n-1)+W+a/2+o(x/\log x)-b(1+\epsilon),
\]
since \(nD(p,2)=(p/x)^{-2}+o(1)\) uniformly. As
\(a=O(x/\log x)\) independently of \(\epsilon\), sending
\(\epsilon\downarrow0\) proves the profile formula.

For \(k=o(x/\log x)\) exclusions change the sum by at most
\(k/2\). Hence the scaled prime sum gives
\[
 \frac{\log x}{x} W\longrightarrow
 \int_1^{\sqrt2}(u^{-2}-1/2)\,du=3/2-\sqrt2 .
\]
Using \(e^z-1\sim z\) at zero proves the stated asymptotic.

More generally the worst protection of at most
\(\lfloor\rho x/\log x\rfloor\) primes, for fixed \(\rho\ge0\),
replaces the constant by
\[
 \int_{\min(1+\rho,\sqrt2)}^{\sqrt2}(u^{-2}-1/2)\,du .
\]
Indeed the profile error is uniform in this class (otherwise choose
a violating sequence). The sum is minimized by protecting the smallest
primes in its interval first, since the weights decrease. This differs
from deleting the interval up to the displayed lower limit times \(x\)
by only \(o(x/\log x)\) terms, by the prime counts, with deletion
capped at the whole interval. The same scaled sum argument applies.
