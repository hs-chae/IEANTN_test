# Protected improvements to a least common multiple

Write $L=L_n=\operatorname{lcm}(1,\ldots,n)$ and let $\sigma$ sum positive
divisors. A candidate is a positive integer $m<L$ with
$v_s(m)=v_s(L)$ for every prime in a given finite set $S$.
Even 2 may be protected.

**Conclusion.** Under the supplied unconditional occupancy theorem
(at least seven primes in $(y,1.01y]$ for every real $y\ge9968$),
for each integer $n\ge9968^2$ and $|S|\le4$, at least $n$ different
candidates satisfy
$$\sigma(m)>(1+14/n)\sigma(L).$$

### Exchange with an integer multiplier

Put $F(a)=\sigma(a)/a$. By unique factorization it is the product
of $1+p^{-1}+\cdots+p^{-v_p(a)}$ over primes $p$, so it cannot
decrease on passing to a multiple. Every prime in $(\sqrt n,n]$
occurs exactly once in $L$, since in general $v_p(L)$ is the largest
integer $e$ with $p^e\le n$.

Take disjoint sets $P,Q$ of primes in $(\sqrt n,n]$ outside $S$.
Put $D=\prod_{q\in Q}q/\prod_{p\in P}p$ and $h=|S|$.
For $0<\eta<1$ there are at least
$$\left\lceil \eta D\,2^{-h}-2^h\right\rceil$$
distinct candidates with
$$\log\frac{\sigma(m)}{\sigma(L)}>
\sum_{p\in P}\frac1{p^2+p+1}-\sum_{q\in Q}\frac1q
-\frac{\eta}{1-\eta}.$$
Indeed take $m=(L/D)a$ for integers $a$ in $((1-\eta)D,D)$
divisible by no member of $S$. For each subset of $S$, multiples
of its product in the interval number within one of the interval
length divided by that product (by rounding the endpoints).
Inclusion-exclusion gives at least
$\eta D\prod_{s\in S}(1-1/s)-2^h$ choices. They give distinct
integers of the required size and valuations. In $F(L/D)/F(L)$
the factors are $1+1/(p^2+p)$ for $p\in P$ and
$1/(1+1/q)$ for $q\in Q$. Use $F(m)\ge F(L/D)$,
$m/L>1-\eta$ and $x/(1+x)\le\log(1+x)\le x$ for $x>-1$
(by integration). No coprimality with the exchanged primes is required.

### Parameter theorem

Suppose every $(y,uy]$, $y\ge T\ge1$, contains at least $K$ primes,
where $u>1$. For positive integers $i,j$ set $A=u^i,B=u^j$.
Let $n\ge N\ge T^2$ and $AB<\sqrt N$. For $|S|\le H$
choose nonnegative integers $k\le iK-H$, $r\le jK-H$.
For $0<d<N$ define
$$C=\frac{k}{A^2+A/\sqrt N+1/N}-rB-\frac d{1-d/N}.$$
There are at least
$$\left\lceil \frac{d\, n^{r-k/2-1}}{2^H A^k B^r}-2^H\right\rceil$$
candidates with $\sigma(m)>(1+C/n)\sigma(L)$.
Indeed $(\sqrt n,A\sqrt n]$ and $(n/B,n]$ are disjoint unions
of respectively $i,j$ successive occupancy intervals, the second
starting above the first. Choose $k,r$ unprotected primes respectively.
Now $D\ge n^{r-k/2}/(A^k B^r)$, and the exchange with $\eta=d/n$
gives log gain $>C/n$. Exponentiate using $e^t\ge1+t$.

For the stated conclusion use $T=9968$, $K=7$, $u=101/100$,
$N=T^2$, $H=4$, $(i,j)=(10,6)$, $(k,r)=(66,36)$, $d=1/10$.
By powering, $A<1.11$, $B<1.07$, so
$A^2+A/T+1/N<1.25$, $d/(1-d/N)<0.11$, and
$$C>66(0.8)-36(1.07)-0.11=14.17.$$
Also $A^{66} B^{36}=u^{876}<10^5$
(e.g. $u^{100}<3$ by the binomial expansion and
$\sum_{\ell\ge0}1/\ell!<3$ by geometric comparison).
Thus the count exceeds $n^2/16000000-16>n$.

In fact one can take **$C=15$ and at least $100n$ candidates**
(as weakened output bounds). Here are integer arithmetic checks
specified by rational inequalities: with the same parameters,
$$1577/100<C<1578/100,\qquad
101<\frac{N}{160u^{876}}-\frac{16}N<102.$$
These follow by substitution and cross multiplication (use
$u^e=101^e/100^e$). The middle expression in the second check
is the pre-ceiling count divided by $n$ at $n=N$, and this
ratio is increasing.

### Further result: sharp uniform first order and worst protection

Write $X=\sqrt n$, $M=X/\log n$, and let $G(n,S)$ be the largest
$\log(\sigma(m)/\sigma(L))$ among candidates. For each fixed $b\ge0$,
uniformly for $|S|\le bM$, candidates exist for all sufficiently
large $n$, and
$$G(n,S)=\frac1n
 \sum_{\substack{X<p\le\sqrt2 X\\ p\notin S}}
 \left(\frac{n}{p^2}-\frac12\right)+o(M/n), \tag{1}$$
where $p$ ranges over primes. Consequently
$$\lim_{n\to\infty}\frac nM\min_{|S|\le bM}G(n,S)
=\frac2z+z-2\sqrt2,\qquad z=\min(1+b/2,\sqrt2). \tag{2}$$
In particular, fixed protection budgets leave the leading constant
$3-2\sqrt2$ unchanged. A zero limit asserts nothing about the sign
at smaller scales.

Here we use only the classical unconditional prime number theorem
$\pi(t)\sim t/\log t$ (A. Selberg, *An elementary proof of the
prime-number theorem*, Ann. of Math. (2) **50** (1949), 305–313;
in the formulation $\sum_{p\le t}\log p\sim t$, divide by $\log t$
for a lower bound on $\pi(t)$, and for an upper bound count primes
up to $t/\log^2 t$ trivially and divide the weight by
$\log(t/\log^2 t)$ for the rest).
Thus for fixed $0<c<d$ the number of primes in $(cX,dX]$ is
$(2(d-c)+o(1))M$.

For the lower bound take $P$ to be the set in (1), of size $k=O(M)$.
Fix $0<\delta<1/2$, and take $Q$ of size
$$r=\left\lceil k/2+(2b+5)M/\log n\right\rceil$$
from $((1-\delta)n,n]$ outside $S$. There are enough primes by the
prime number theorem since $\delta n/\log n$ dominates $M$, and
these ranges are disjoint for large $n$. We have
$$\log D\ge (r-k/2)\log n-r\log 2-(k/2)\log 2
\ge (2b+3)M$$
for large $n$, since $k\le M$ eventually and $r\le M$.
Hence $D/n>4^{|S|}$
since $\log n=o(M)$ and $2b+3>b\log 4$.
Use the exchange with $\eta=1/n$. The count is positive and
$$nG(n,S)\ge \sum_{p\in P}n/p^2-O(k/X)-r/(1-\delta)-O(1),$$
by subtracting the fractions with denominators $p^2$ and
$p^2+p+1$. As $r=k/2+o(M)$, the deficit from the sum in (1)
after scaling by $n$ is at most $\delta M+o(M)$.
Letting $\delta$ decrease to zero proves the uniform lower estimate.

For the upper bound charge a price
$\lambda=1/((n+1)\log n)$ per unit of log size.
The log gain is bounded above by
$$\log(F(m)/F(L))-\lambda\log(m/L)$$
since $m<L$. The contribution to $\log F$ of exponent step
$a-1\to a$ at $p$ is
$$w(p,a)=\log\left(1+\frac{p-1}{p^{a+1}-p}\right),\qquad
\frac{1-1/p}{p^a}\le w(p,a)\le p^{-a},$$
by the same logarithm bounds or by dividing the new term by
the partial geometric sums. For steps in $L$ we have
$w\ge\lambda\log p$: for $p\le X$ use $p^a\le n$ and
$\log p\le(\log n)/2$, and for $X<p\le n$ use
$w(p,1)=\log(1+1/p)\ge1/(p+1)$.
Thus removals make nonpositive contributions to the upper bound.
For $p>n$ even the first addition has nonpositive net value
since $1/p\le1/(n+1)$.

Among additions for $p\le n^{1/3}$ the total weight is at most
$2n^{1/3}/n$ by summing geometric tails starting with $p^{-a}<1/n$.
For $n^{1/3}<p\le X$ it is
$\le\sum_{j>n^{1/3}}2/j^3=O(n^{-2/3})$ over integers $j$;
similarly steps $a\ge3$ above $X$ total $O(1/n)$.
All are $o(M/n)$. The remaining possible steps are squares
of unprotected primes in $(X,n]$. Their positive net contributions
are bounded by
$$\max(0,p^{-2}-1/(2(n+1))).$$
Replacing $n+1$ by $n$ costs $O(n^{-2})$ per prime, hence
$O(1/n)$ in total. This proves (1).

Finally the sum is minimized by protecting the first
$\lfloor bM\rfloor$ primes in its interval, or all if fewer.
By the interval count above this differs from deleting through
$zX$ by $o(M)$ terms of bounded size. The remaining sum divided
by $M$ converges, by upper and lower sums on fixed partitions
using that same count, to
$\int_z^{\sqrt2}(2/t^2-1)\,dt$, giving (2) by uniformity.
