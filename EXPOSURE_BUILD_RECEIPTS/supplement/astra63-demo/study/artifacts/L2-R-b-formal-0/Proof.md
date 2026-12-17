# Protected improvements to an initial least common multiple

Write $L=\operatorname{lcm}(1,\ldots,n)$, and say $m$ respects a finite set
$S$ of primes if $v_s(m)=v_s(L)$ for every $s\in S$.
All logarithms are natural. No RH is needed.

**Conclusion.** For every integer $n\ge11562^2$ and every $S$ with
$|S|\le6$, even allowing 2, at least $10n$ distinct positive integers
$m<L$ respect $S$ and satisfy
$$\sigma(m)>(1+20/n)\sigma(L).$$

## A transfer theorem

Suppose every $(y,by]$, $y\ge T$, contains at least $K$ primes, with
$b>1$, $T\ge1$ and $K$ a positive integer. Put $x=\sqrt n$, $n>1$,
and take positive integers $u,v,r,d$ and a nonnegative integer $h\ge |S|$.
Assume
$$x\ge T,\qquad A=b^u,\quad B=b^v,\qquad Ax\le n/B,\qquad
r+h\le uK,\quad d+h\le vK.$$
For any $0<w<n$, put
$$
Y=\frac{n^{d-r/2}}{A^r B^d},\qquad
C=\frac{r}{A^2+A/x+1/n}-dB-\frac{w}{1-w/n}.
$$
Then there are at least
$$\frac{wY}{n(h+1)}-2^h$$
distinct positive $m<L$ respecting $S$ with
$\sigma(m)/\sigma(L)>\exp(C/n)$.

Indeed choose outside $S$ distinct primes $p$ in $(x,Ax]$ and $q$
in $(n/B,n]$, respectively $r$ and $d$ in number, using the disjoint
successive ratio-$b$ intervals within each range. Both ranges start at
or above $T$, and all these primes have exponent one in $L$ since
$v_\ell(L)$ is the largest $j$ with $\ell^j\le n$. Let $P,Q$ be the
respective products and set $X=Q/P\ge Y$.
Use every integer $a$ in
$$[(1-w/n)X,X)$$
divisible by no prime of $S$, and take $m=(L/Q)Pa$.
These integers $m$ are distinct, positive, respect $S$, and have
$m/L=a/X<1$. In any half-open interval of length $H$, multiples of a
positive integer $D$ number within one of $H/D$ by rounding endpoints.
Thus inclusion-exclusion gives at least
$H\prod_{s\in S}(1-1/s)-2^{|S|}$ allowed integers. The product is at
least $1/(h+1)$ since the $i$th smallest prime in $S$ is at least $i+1$.
This proves the count.

By factorization of divisors,
$F(k)=\sigma(k)/k=\prod_{\ell\mid k,\ \ell\ \mathrm{prime}} F_\ell(v_\ell(k))$,
where $F_\ell(j)=\sum_{i=0}^j\ell^{-i}$. In particular $F$ cannot
decrease on multiplication by **any** positive integer. Hence
$$
\log\frac{\sigma(m)}{\sigma(L)}
\ge \log(1-w/n)+\sum_p\log(1+1/(p^2+p))-\sum_q\log(1+1/q)> C/n.
$$
Here $t/(1+t)\le\log(1+t)\le t$ for $t>-1$, strictly for $t\ne0$,
by integration. This proves the theorem. The construction spends extra
large primes to make $X$ large; it does not need a prime in the rounding interval.

Apply the granted unconditional occupancy result $(b,T,K)=(1.01,11562,9)$
with
$$(u,v,r,d,h,w)=(11,6,90,48,6,1).$$
We have $n>10^8$, $x>10^4$, and the range and count conditions hold
($96\le99$, $54\le54$). By rational arithmetic
$$A<1.116,\qquad A^2<1.245,\quad B<1.062,\qquad
A^{90}B^{48}=1.01^{1278}<10^6.$$
Thus $Y>n^3/10^6$, so the count exceeds $100n/7-64>10n$.
Also $C>90/1.25-48(1.062)-1.001>20$.
Using $e^t\ge1+t$ proves the conclusion.

## Further consequence: the asymptotically sharp protection profile

Put $H=x/\log n$ and $f(t)=t^{-2}-1/2$. For fixed $M>0$, uniformly
for $|S|\le MH$, let $R(n,S)$ be the maximum of $\sigma(m)/\sigma(L)$
over positive $m<L$ respecting $S$ (nonempty for sufficiently large $n$
as shown below). Then
$$
R(n,S)=1+\frac1n\sum_{\substack{x<p\le\sqrt2 x\\p\notin S}} f(p/x)
+O_M\left(\frac H{n\log n}\right),                                      \tag{1}
$$
with sums over primes. In particular, for fixed $\alpha\ge0$,
$$
\lim_{n\to\infty} x\log n\left(\min_{|S|\le\alpha H} R(n,S)-1\right)
=2\int_{\min(1+\alpha/2,\sqrt2)}^{\sqrt2} f(t)\,dt.                 \tag{2}
$$
Both formulas also hold with protection restricted to odd primes.
Thus the leading constant without protection or with $o(H)$ protected
primes is $3-2\sqrt2$; the worst-case leading gain vanishes at
$\alpha=2(\sqrt2-1)$.

For the prime counts we use only
$\pi(z)=z/\log z+z/\log^2 z+O(z/\log^3 z)$ as $z\to\infty$,
from P. Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. **45** (2018), 227–251, Theorem 5.1 (first estimate,
$z\ge4\cdot10^9$). In particular, for fixed $1\le a<b$,
$(ax,bx]$ contains $(2(b-a)+o(1))H$ primes, by substitution.

**Upper bound.** For each prime $p$ and exponent step $j-1\to j$ put
$$
D(p,j)=\log(F_p(j)/F_p(j-1)),\qquad
E(p,j)=D(p,j)-\frac{\log p}{n\log n}.
$$
The logarithm inequalities above give
$(1-1/p)p^{-j}\le p^{-j}/F_p(j)\le D(p,j)\le p^{-j}$.
Since
$$
\log(\sigma(m)/\sigma(L))=
(1+1/(n\log n))\log(m/L)+\sum_{\rm added} E-\sum_{\rm removed} E,
$$
we may drop the first term and bound each positive contribution separately.
Steps are taken between the exponents of $L$ and $m$, never at $p\in S$.

Removed steps have $p^j\le n$, so $-E\le 1/(pn)$; summed over
at most $\log n/\log 2$ steps per prime this costs
$O(\log^2 n/n)$ by comparison with the harmonic sum.
Added steps have $p^j>n$; for $p>n$ none contribute positively.
For $p\le n^{1/3}$ the geometric tails of $p^{-j}$ sum to at most
$2n^{1/3}/n$ in total. For $n^{1/3}<p\le x$ the tails start at $j=3$
and total $O(n^{-2/3})$ by summing $2k^{-3}$ over integers $k>n^{1/3}$
and comparing with the integral. For $x<p\le n$ the same argument
bounds steps $j\ge3$ by $O(1/n)$. Finally
$E(p,2)\le f(p/x)/n$ for $x<p\le n$, positive upper bounds occurring
only below $\sqrt2 x$. All errors are $O(H/(n\log n))$, proving the
desired upper estimate for $\log R$.

**Matching construction.** Use all $r$ unprotected primes in
$(x,\sqrt2 x]$ for $P$; $r=O(H)$, possibly zero (empty product one).
Take $h=|S|$, $Z=n^2(h+1)4^h$, $U=n(1-1/\log n)$, and
$$d=\left\lceil\frac{\log(PZ)}{\log U}\right\rceil
=r/2+O_M(H/\log n).$$
Indeed $\log P=(r/2)\log n+O(r)$, $\log Z=O_M(\log n+H)$ and
$\log U=\log n+O(1/\log n)$. There are enough unprotected primes
in $(U,n]$ to form $Q$ with $d$ factors: the prime count there is
$\sim n/\log^2 n$ by the cited estimate (the derivative of the two
main terms together is $1/\log z-2/\log^3 z$), much larger than $d+h$.
Thus $X=Q/P\ge Z$. The rounding argument with $w=1$ supplies at least
$n4^h-2^h$ choices, each with
$$
\log\frac{\sigma(m)}{\sigma(L)}
\ge \log(1-1/n)+\sum_{p\mid P}\frac{1}{p^2+p+1}-d/U
=\frac1n\sum_{p\mid P} f(p/x)+O_M(H/(n\log n)).
$$
Indeed each summand differs from $p^{-2}$ by $O(x^{-3})$.
This matches the upper estimate. Exponentiation gives (1), since the
square of $O(H/n)$ is absorbed by the error.

To minimize the main sum remove the first $\lfloor\alpha H\rfloor$
primes of its full interval, or all if fewer, since $f$ decreases.
Cutting instead at $x\min(1+\alpha/2,\sqrt2)$ changes only $o(H)$
terms by the fixed-interval prime counts. Those same counts imply that
the sum on the remaining fixed scaled interval divided by $H$ tends
to twice the indicated integral: partition into equal subintervals,
bound by the endpoint values on each, take the limit bounds and then
let the mesh tend to zero. This proves (2) by uniformity of (1).
