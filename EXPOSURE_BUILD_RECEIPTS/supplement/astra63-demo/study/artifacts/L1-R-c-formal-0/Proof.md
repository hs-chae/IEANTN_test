# Protected improvements to the initial-segment LCM

Write $L=\operatorname{lcm}(1,\ldots,n)$, $x=\sqrt n$, and $F(m)=\sigma(m)/m$ for positive integers. Say $m$ respects $S$ if $v_s(m)=v_s(L)$ for each prime $s\in S$. All results below are unconditional.

**Benchmark.** For $n\ge9968^2$ and any set of at most four odd primes, there are more than
$$4\cdot10^{14}\,(x/9968)^6$$
distinct respecting integers $m$ with
$$ (1-1/(4n))L<m<L,\qquad \sigma(m)>(1+33/n)\sigma(L). $$
In fact protection may include 2 with a reduced count.

### Transfer rule

A prime just above $x$ earns almost $1/n$ in relative divisor-density gain when doubled in exponent, while a prime near $n$ costs about $1/n$ when removed but frees about twice as much logarithmic size. We leave some of this size for a freely chosen integer multiplier.

Take disjoint sets of primes $P,Q\subset(x,n]$ avoiding the protected set $S$, $|S|\le r$. Write $h=|P|$, $R=\prod_{q\in Q}q/\prod_{p\in P}p$ (the denominator is the entire second product), and take $0<\eta\le n/2$. There are at least
$$ D\eta R/n-2^r,\qquad D\le\prod_{s\in S}(1-1/s), $$
distinct respecting integers in $((1-\eta/n)L,L)$ with
$$ n\log(\sigma(m)/\sigma(L))>
\sum_{p\in P}\frac{n}{p(p+1)}-\frac h{2n}-\sum_{q\in Q}\frac n q-2\eta. \tag{1} $$
One may use $D=1/(r+1)$ by ordering the primes and bounding the $i$th below by $i+1$.

Indeed, in the open interval $((1-\eta/n)R,R)$ take every integer $t$ avoiding divisibility by the protected primes. The count follows by expanding the product of the nondivisibility indicators: the number of multiples of each subset product differs from interval length divided by that product by at most one. Put $m=tL/R$. This is integral since every $q$ occurs in $L$; it gives distinct integers and preserves all required valuations. Each prime $p$ has exponent in $L$ the largest $a$ with $p^a\le n$, in particular one on both sets. Factoring the divisor sum gives local factors $1+1/p+\cdots+1/p^a$ for $F$, increasing with the exponent. Thus $F(m)/F(L)$ is at least
$$ \frac{\prod_{p\in P}(1+1/(p(p+1)))}{\prod_{q\in Q}(1+1/q)} $$
even if $t$ restores deleted primes. Now use $u-u^2/2\le\log(1+u)\le u$ for $u\ge0$, and $\log(1-v)\ge-2v$ for $0\le v\le1/2$, by integration, proving (1).

Suppose for positive integers $K$ and real $T>0$ every $(y,By]$, $y\ge T$, has at least $K$ primes, $B>1$. Choose positive integers $a,b,h,d$ with
$$x\ge T,\quad n/B^b\ge T,\quad x\ge B^{a+b},\quad
h+r\le aK,\qquad d+r\le bK.$$
Form a list $U$ of the largest $h$ entries from $K$ copies of $B,B^2,\ldots,B^a$, and $V$ analogously with $d,b$. Then for any such protection the count above can use
$$ R_0= x^{2d-h}/(\prod U\prod V) $$
instead of $R$ (for $D>0$), and the right side of (1) may be replaced by
$$ C=\sum_{u\in U}1/(u(u+1/x))-h/(2n)-\sum_{v\in V} v-2\eta. $$
Thus a positive count bound gives $\sigma(m)>(1+C/n)\sigma(L)$ by exponentiation.
Indeed take $K$ candidates in each successive band $(xB^{i-1},xB^i]$ for $1\le i\le a$ and $(n/B^j,n/B^{j-1}]$ for $1\le j\le b$. These are disjoint. After excluding $S$, choose any $h,d$ respectively. In sorted order their upper labels for $p/x,n/q$ are bounded termwise by $U,V$, giving both replacements.

Apply the given occupancy theorem with $B=101/100$, $T=9968$, $K=7$, taking
$$ (a,b,h,d,r,\eta)=(20,11,136,72,4,1/4). $$
The size conditions hold ($B^{31}<2$). Here are rational bounds (sum the geometric series or clear denominators):
$$
\begin{aligned}
\sum_{u\in U}1/(u(u+1/x))&\ge
(9998/10000)\,7\sum_{i=1}^{20}B^{-2i}-4>110.32,\\
\sum_{v\in V}v&\le7\sum_{j=1}^{11}B^j-5<76.78,\\
R_0/n&= x^6/B^{1923}>4.804\cdot10^{15}(x/9968)^6 .
\end{aligned}
$$
The exponent is $7(210+66)-4-5=1923$ because the omitted entries are all $B$. The first estimate uses $1/(1+1/x)>0.9998$. Thus $C>33$. For odd primes $D=1/3$ works by multiplying the factors at $3,5,7,11$; even allowing 2, $D=1/5$ gives more than $2.4\cdot10^{14}(x/9968)^6$ witnesses. This proves the benchmark.

### Sharp large-scale protection law

Let $H=x/\log x$ and let $r=r(n)$ be nonnegative integers with $r/H\to\alpha\ge0$ finite. Define $M(n,r)$ as the minimum, over sets of at most $r$ odd primes, of the maximum of $\sigma(m)/\sigma(L)$ for respecting $1\le m<L$. For $n\ge2$ the choices are nonempty ($L/2$ works) and only finitely many ratios are possible. Then
$$ \lim_{n\to\infty}\frac n H(M(n,r)-1)
=\int_{\min(1+\alpha,\sqrt2)}^{\sqrt2}(u^{-2}-1/2)\,du. \tag{2} $$
Thus even with fixed protection the best guaranteed coefficient of $1/n$ grows like $(3/2-\sqrt2)H$.

We use only the unconditional prime number theorem here: in the form $\vartheta(z)=\sum_{p\le z}\log p\sim z$ it follows, for instance, from P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. **45** (2018), 227–251, Theorem 4.2 ($k=1$, $\eta_1=1.2323$, $z\ge2$). Consequently for fixed $0<A<B$, the count in $(Ax,Bx]$ is $(B-A+o(1))H$ by bounding the logarithms between the endpoint values. By upper and lower Riemann sums, sums of continuous weights of $p/x$ there, divided by $H$, converge to the corresponding integral. In particular on $(x,\sqrt2 x]$, deleting the first $r$ primes (or all if fewer), the remaining sum of $w(p/x)$ for $w(u)=u^{-2}-1/2$, divided by $H$, tends to the right side of (2): deletion differs from cutting at the stated lower endpoint by $o(H)$ terms when $\alpha\le\sqrt2-1$, and otherwise deletes all.

For the lower bound use (1) with $P$ all unprotected primes on this interval and
$$ d=\lceil h/2+H/\sqrt{\log x}\rceil,\qquad \eta=1. $$
For fixed $0<\delta<1/2$ take $d$ unprotected primes $Q$ in $((1-\delta)n,n]$, possible for large $n$ by the same prime count at scale $n$, since $h,r=O(H)$. Uniformly,
$$ \log R\ge(2d-h)\log x+d\log(1-\delta)-h\log\sqrt2
\ge 2H\sqrt{\log x}-O(H), $$
so the count is positive even with $D=1/(r+1)$. Since $n/(p(p+1))=(x/p)^2+O(1/x)$, (1) gives
$$ n\log(\sigma(m)/\sigma(L))\ge
\sum_{p\in P} w(p/x)-\frac{\delta h}{2(1-\delta)}-o(H). $$
The sum is smallest if the earliest primes are protected, since $w$ decreases and is nonnegative. Divide by $H$ and let $\delta\downarrow0$ after taking the lower limit.

For the matching upper bound choose precisely that earliest protection. Set
$\lambda=\log(1+1/n)/\log n$. For $m<L$, the log of its divisor-sum ratio is at most the change from $L$ to $m$ in
$\log F(m)-\lambda\log m$. The increment at the $j$th copy of a prime $p$ in this expression is
$$ b(p,j)=\log\left(1+\frac{1-1/p}{p^j-1}\right)-\lambda\log p. $$
Every copy in $L$ has nonnegative increment: for $j=1$ this follows from $p\le n$, and for $j\ge2$ the log term is at least $\log(1+1/(2n))\ge\tfrac12\log(1+1/n)$ while $p\le x$. Thus removals cannot help. We need only bound positive increments outside $L$ at unprotected primes.

For $p\le x^{4/5}$ the sum per prime is at most $2/n$, by summing $p^{-j}$ over $p^j>n$ (the fraction inside the logarithm after the 1 is at most $p^{-j}$). For $x^{4/5}<p\le x$ only $j\ge3$ need consideration and the total is $O(\sum_{k>x^{4/5}}k^{-3})=O(x^{-8/5})$ by integral comparison. Both bounds after summation are $o(H/n)$. For $p>x$, copies with $j\ge3$ likewise total $O(x^{-2})$. The second copy contributes nothing positive for $p\ge2x$, since $p^{-2}\le1/(4n)$ and $\lambda\log p\ge\tfrac12\log(1+1/n)$. First copies for $p>n$ also have negative increment. On $x<p\le2x$ we have uniformly
$$ n b(p,2)=w(p/x)+o(1) $$
by the log bounds above and $\log p/\log n=1/2+O(1/\log n)$. Hence summing positive parts over these $O(H)$ primes gives, after scaling by $n/H$, at most the claimed integral plus $o(1)$. This proves the limit for $\log M$ and thus (2) since $H/n\to0$ and $e^z=1+z+O(z^2)$ near zero.
