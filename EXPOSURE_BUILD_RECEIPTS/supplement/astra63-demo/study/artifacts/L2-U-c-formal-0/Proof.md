# Protected divisor sums: a product exchange and a sharp stability law

Write $L=\mathrm{lcm}(1,\ldots,n)$, $x=\sqrt n$, and let $\sigma$ sum positive divisors. Protection means exact preservation of each indicated prime exponent, including zero.

## A transfer theorem

Let $n\ge2$ be integral. Suppose there are at least $a+h$ primes in $(x,Ax]$ and $b+h$ in $(n/B,n]$, with $A,B>1$, $AB<x$, and $a,b,h$ nonnegative integers. In particular, given occupancy $K$ on every $(y,Ry]$ for $y\ge T$, $R>1$, one may take
$$
 A=R^i,\quad B=R^j,\quad x,n/B\ge T,\quad
 a+h\le iK,\quad b+h\le jK
$$
for positive integers $i,j$, by concatenation. For $0<w<n$ put
$$
 D=\frac{a}{A^2+A/x+1/n}-bB-\frac{w}{1-w/n},
 \qquad
 M=\frac{w}{n(h+1)}\frac{(n/B)^b}{(Ax)^a}-2^h .
$$
For **every** set of at most $h$ protected primes there are at least $M$ distinct positive integers $m<L$ with
$$
 n\log(\sigma(m)/\sigma(L))>D,
 \qquad \sigma(m)>(1+D/n)\sigma(L).
$$

Indeed take unprotected primes from the two intervals, respectively $a,b$ of them, with products $P,Q$. All are distinct and occur exactly once in $L$, since $v_p(L)$ is the largest $e$ with $p^e\le n$. Write $H=Q/P$. Take
$$
 m=(L/Q)P r,\qquad (1-w/n)H<r<H
$$
with integer $r$ divisible by no protected prime. These are distinct, positive, smaller than $L$ and respect protection. In an open interval of length $d$ the count of multiples of any integer $k>0$ differs from $d/k$ by at most one (round the two endpoints). Inclusion-exclusion thus gives at least $d\prod_{s\in S}(1-1/s)-2^{|S|}$ allowable integers. The $i$th smallest protected prime is at least $i+1$, giving product at least $1/(h+1)$ by telescoping. This proves the count.

By the unique prime decomposition of divisors, $F(u)=\sigma(u)/u$ is the product of $\sum_{j=0}^{v_p(u)}p^{-j}$ over primes, hence cannot decrease on multiplying by $r$, without any coprimality condition with $L,P,Q$. Consequently
$$
 \log\frac{\sigma(m)}{\sigma(L)} >
 \log(1-w/n)+\sum_{p\mid P}\log(1+1/(p^2+p))
 -\sum_{q\mid Q}\log(1+1/q).
\tag{1}
$$
Integrating $1/t$ gives $z/(1+z)\le\log(1+z)\le z$ for $z>-1$, yielding the result (also use $\exp u\ge1+u$).

## Numerical instance

Use the given occupancy theorem ($K=9,R=1.01,T=11562$ for real starts). For $n\ge11562^2$ take $i=j=2$, $h=6$, $a=12$, $b=8$, $w=1/10$. Then $A=B<1.021$, so separation and both start conditions hold. We have
$$
 A^2+A/x+1/n<1.05,\qquad
 D>12/1.05-8(1.021)-0.101>3.
$$
Also $A^{20}<2$ (even $(1.021)^{20}\le1/(1-20\cdot0.021)$ by binomial expansion and a geometric sum). Thus $M>n/140-64>n/200$. In particular **$c=3$ works with more than $n/200$ witnesses**, even allowing protection of 2.

In fact **$c=6$ with more than $n$ witnesses works for up to 50 protected primes**. Take $i=j=10$, $h=50$, $a=40$, $b=24$, $w=1/10$. Then $A=B<1.105$ (by powering), so again separation and the start conditions hold. We have $A^2+A/x+1/n<1.222$, whence
$$
 D>40/1.222-24(1.105)-0.101>6.
$$
As $1.105^8<9/4$ and $(9/4)^8<1024$,
$$
 M>n^3/(510\cdot1024)-2^{50}>n
$$
(the last inequality already holds at $10^8$ and persists by dividing by $n$).

## Sharp asymptotic tradeoff

Let $N=x/\log x$. For fixed $\alpha\ge0$, minimize over sets of at most $\lfloor\alpha N\rfloor$ protected primes the maximum of
$$
 n\log(\sigma(m)/\sigma(L))
$$
over protected-compatible $1\le m\le L$ (include $L$ as baseline). Call the value $V$. Only primes up to $L$ matter so extrema exist. With or without the odd restriction,
$$
 \lim_{n\to\infty} V/N=
 \int_{\min(1+\alpha,\sqrt2)}^{\sqrt2}(t^{-2}-1/2)\,dt .
\tag{2}
$$
If arbitrary primes can be protected and $\alpha>\sqrt2-1$, then even $V=0$ eventually, with strict loss for every smaller compatible integer for a suitable protection.

We use only the ordinary unconditional prime number theorem, for example by squeezing in P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Cor. 5.2 (5.3), valid on both sides for argument at least 599. Thus on $(x,cx]$ for fixed $c>1$, the prime count is $(c-1+o(1))N$, and sums of continuous weights of $p/x$ divided by $N$ tend to the corresponding integrals by upper and lower step sums. For a nonnegative decreasing continuous weight, deleting up to $\lfloor\alpha N\rfloor$ terms leaves least sum when deleting the first such terms (or all if fewer); this differs from cutting at $\min(1+\alpha,c)x$ by only $o(N)$ terms by the same count.

For the lower bound assume $\alpha<\sqrt2-1$ and take all unprotected primes in $(x,\sqrt2 x]$ for $P$, numbering $a=\Theta(N)$ uniformly. Fix $0<\epsilon<1/4$, take $b=\lceil(1/2+\epsilon)a\rceil$ unprotected primes in $((1-\epsilon)n,n]$ for $Q$ (available by the prime number theorem). These intervals are separated for large $n$. Here
$$
 \log H\ge b\log((1-\epsilon)n)-a\log(\sqrt2 x)
 \ge \epsilon a\log n-O(a).
$$
Thus with $w=1$ the inclusion-exclusion bound $H/(n(\lfloor\alpha N\rfloor+1))-2^{\lfloor\alpha N\rfloor}$ tends to infinity. Using (1) before replacing individual weights by their minimum gives
$$
 n\log(\sigma(m)/\sigma(L))\ge
 \sum_{p\mid P}((p/x)^{-2}-1/2)
 -\left(\frac{1/2+\epsilon}{1-\epsilon}-1/2\right)a-O(1+a/x),
$$
since $n/(p^2+p+1)=(p/x)^{-2}+O(1/x)$ there. Apply the deletion estimate, divide by $N$ and let $\epsilon$ decrease to zero. For larger $\alpha$ the baseline suffices.

For the upper bound charge $\lambda=1/((n+1)\log n)$ per unit of log size, maximizing instead $\log F(u)-\lambda\log u$, whose change from $L$ to $m\le L$ dominates the log divisor-sum change, strictly for $m<L$. Its marginal increase on adding the $k$th copy of $p$ is
$$
 \log(1+1/(p+\cdots+p^k))-\lambda\log p,
$$
decreasing in $k$. Every copy in $L$ has nonnegative marginal: for $k=1$ the log term is at least $1/(n+1)$, and for $k\ge2$ it is at least $1/(1+p+\cdots+p^k)>1/(2n)$ while $p\le x$. Thus removals cannot help.

All additions at $p\le x$ together gain only $o(N)$ after scaling by $n$: ignoring charges and writing $e=v_p(L)$, the scaled log gain per prime is at most $2n/p^{e+1}<2$ by the geometric tail. Count trivially up to $n^{1/3}$, and above that sum $2n/p^3$ even over integers, giving $O(n^{1/3})$. For $p>n$ even the first marginal is negative since $1/p\le1/(n+1)$. For $x<p\le n$ only the second copy can help for large $n$ (third log term at most $1/x^3$), and its scaled marginal is at most
$$
 (p/x)^{-2}-n/(2(n+1)).
$$
This is negative above $2x$ and on $(x,2x]$ its positive part is at most $\max(0,(p/x)^{-2}-1/2)+O(1/n)$. Protect the first $\lfloor\alpha N\rfloor$ primes above $x$, all odd for large $n$. The deletion estimate proves the matching upper bound.

Finally, for $\alpha>\sqrt2-1$ choose $\sqrt2<c<1+\alpha$. Protect all primes in $(x,cx]$ and all up to $2n^{1/3}$, within budget eventually. In the remaining range $2n^{1/3}<p\le x$ the scaled log term for an addition is at most $n/p^3<1/8$ against scaled charge at least $n/(3(n+1))$. Above $cx$ the preceding bounds exclude any gain for large $n$. This proves the strict assertion.
