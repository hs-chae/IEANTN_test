# Protected improvements of the divisor sum

Let $n\ge2$ be integral, $L=\operatorname{lcm}(1,\ldots,n)$,
$\sigma$ the sum of positive divisors and $S$ a finite set of primes. Call
$m$ admissible if it is a positive integer below $L$ and
$v_s(m)=v_s(L)$ for all $s\in S$. We allow even 2 in $S$.

**Result.** For $n\ge9968^2$ and $|S|\le10$ there are more than $n/1200$
admissible $m$ with
$$\sigma(m)>(1+10/n)\sigma(L).$$
We give a transfer rule and also determine the asymptotically sharp
worst-case gain for growing protection budgets.

## Transfer rule

Suppose every $(y,wy]$ for real $y\ge T$ contains at least $K$ primes,
where $w>1$. Choose positive integers $i,j,r,b$, put $A=w^i,B=w^j$,
and assume
$$\sqrt n\ge T,\quad AB<\sqrt n,\quad r+h\le iK,\quad b+h\le jK,
\qquad |S|\le h.$$
For $0<d<n$ and $bB<n$, define
$$
D=\frac{n^{b-r/2}}{B^b A^r},\quad
G=\frac{r}{A^2+A/\sqrt n},\qquad
C=n\left[(1-d/n)(1+G/n)(1-bB/n)-1\right].
$$
Then at least
$$\frac{dD}{n(h+1)}-2^h$$
admissible integers satisfy $\sigma(m)>(1+C/n)\sigma(L)$.

Indeed, use adjacent intervals of ratio $w$ to choose disjoint sets
$P,Q$ of respectively $r,b$ unprotected primes from
$(\sqrt n,A\sqrt n]$ and $(n/B,n]$. Both intervals lie above
$\sqrt n$ and at or below $n$, so these primes occur exactly once in $L$.
Set
$$M=L\prod_{p\in P}p\bigg/\prod_{q\in Q}q,\qquad X=L/M\ge D.$$
The function $F(u)=\sigma(u)/u$ is the sum of reciprocals of divisors,
hence nondecreasing under divisibility and by unique factorization a
product of local geometric sums. Thus
$$
\frac{F(M)}{F(L)}
=\prod_P\left(1+\frac1{p(p+1)}\right)
\prod_Q\left(1-\frac1{q+1}\right)
\ge (1+G/n)(1-bB/n).
$$
Here we keep the linear terms as lower bounds in each product (for
the losses use induction on factors in $[0,1]$).
Use every integer $k\in[(1-d/n)X,X)$ avoiding multiples of primes of $S$.
Then $m=kM$ is admissible and $\sigma(m)/\sigma(L)\ge
(k/X) F(M)/F(L)$, strictly above the claimed threshold by the strict
bound on each deletion ($1/(q+1)<B/n$). Distinct multipliers give distinct integers.
In any half-open interval of length $H$, inclusion-exclusion counts
at least $H\prod_{s\in S}(1-1/s)-2^{|S|}$ such integers:
multiples of each subset product have count within one of length
divided by that product, by rounding both endpoints. The $t$-th smallest
prime in $S$ is at least $t+1$, so the product is at least $1/(h+1)$.
This proves the rule. In particular the extra deletions beyond $r/2$
pay for a long rounding interval without a prime-gap constraint on $k$.

## Numerical application

Use the stipulated unconditional occupancy theorem
$(w,K,T)=(101/100,7,9968)$ and take
$$(i,j,r,b,h,d)=(7,5,38,21,10,1/2).$$
All hypotheses hold since $48\le49$, $31\le35$, $AB<2$ and $n>99000000$.
By integer powering,
$w^{14}<1.15$, $B<1.052$, $w^{371}<50$.
Consequently $D>n^2/50$, $G>33$ (use $A<2$),
$bB<22.1$. Thus
$$ C>33-22.6-33\cdot22.6/n>10 $$
by first combining the two loss factors. The count exceeds
$n/1100-1024>n/1200$, proving the result.

## Sharp protection profile

Put $x=\sqrt n$, $U=x/\log x$ (natural logs), and
$W(t)=t^{-2}-1/2$. For every fixed $H\ge0$, uniformly for $|S|\le HU$,
the admissible set is nonempty for large $n$, and
$$
R(n,S):=\max_{m\ \mathrm{admissible}}\left(\frac{\sigma(m)}{\sigma(L)}-1\right)
=\frac1n\sum_{\substack{x<p\le\sqrt2 x\\p\notin S}} W(p/x)
+o(U/n). \tag{1}
$$
Here and below $p,q$ index primes. Thus for each fixed $\alpha\ge0$
$$
\lim_{n\to\infty}\frac nU\min_{|S|\le\alpha U} R(n,S)
=\int_{\min(1+\alpha,\sqrt2)}^{\sqrt2} W(t)\,dt. \tag{2}
$$
Both formulas hold also when only odd primes can be protected. In
particular the leading constant at fixed protection is
$3/2-\sqrt2$, and $\sqrt2-1$ is the protection threshold for eliminating
gain on this scale, not necessarily for eliminating every improvement.

We use only the unconditional prime number theorem $\pi(z)\sim z/\log z$,
for example directly from P. Dusart, *Explicit estimates of some functions
over primes*, Ramanujan J. **45** (2018), 227–251, Corollary 5.2,
(5.3): the factors multiplying $z/\log z$ are bounded below and above by
$1+1/\log z$ and $1+1.2762/\log z$ for $z\ge599$.

**Upper bound.** Price each unit of log size at
$\lambda=1/((n+1)\log n)$. For $m<L$,
$$\log(\sigma(m)/\sigma(L))\le
\log(F(m)/F(L))-\lambda\log(m/L).$$
In $\log F$ the increment at exponent $e\ge1$ is
$$g_p(e)=\log\left(1+\frac1{p+\cdots+p^e}\right),\qquad
\frac1{1+p+\cdots+p^e}\le g_p(e)\le p^{-e},$$
by integrating $1/t$. It decreases with $e$. Write $a=v_p(L)$,
so $p^a\le n<p^{a+1}$. A deletion cannot contribute positively on
the right: for $a=1$, $g_p(1)\ge1/(n+1)$; for $a\ge2$,
$g_p(a)\ge(1-1/p)p^{-a}\ge1/(2n)$ and $\log p\le(\log n)/2$.
Increases for $p>n$ contribute nonpositively too, since
$g_p(1)\le1/(n+1)$.

For $p\le x$ the total possible positive contribution is $O(n^{-2/3})$:
for each $p\le n^{1/3}$ the tail from $e=a+1$ is bounded by $2/n$,
and for the rest by $2/p^3$, summed even over integers
(use integral comparison). For $x<p\le n$, increments from $e=3$
onwards likewise total $O(1/n)$. At $e=2$, a positive net increment
requires $p^{-2}>\lambda\log p>1/(2(n+1))$, hence $p<2x$.
Uniformly for $x<p<2x$,
$$ n(g_p(2)-\lambda\log p)=W(p/x)+o(1) $$
by the displayed bounds. There are $O(U)$ primes here by the prime
number theorem. Taking positive parts changes each approximation by
at most the same error, and protected primes are skipped. This proves
the upper bound in (1) for log ratios.

**Lower bound.** Use the construction with $P$ all primes in the sum
in (1), $r=|P|=O(U)$, and $Q$ the largest
$$ b=\left\lceil
\frac{\sum_{p\in P}\log p+|S|\log 4+2\log n}{\log(n/2)}
\right\rceil=r/2+o(U) $$
unprotected primes at most $n$. Indeed $\log p=(\log n)/2+O(1)$
on $P$. Uniformly $q/n=1+o(1)$ for $q\in Q$, since for every fixed
$0<\epsilon<1/2$ the interval $((1-\epsilon)n,n]$ contains
$\sim\epsilon n/\log n$ primes, far more than $b+|S|$.
Thus for large $n$ the sets are disjoint, and $q>n/2$ gives
$X\ge4^{|S|} n^2$. Even if $P$ is empty the same construction works.
The counting argument with $d=1$ yields a multiplier since
$n4^{|S|}/(|S|+1)>2^{|S|}$. Hence
$$
\log\frac{\sigma(kM)}{\sigma(L)}
\ge\log(1-1/n)+\sum_P g_p(2)-\sum_Q g_q(1)
=\frac1n\left(\sum_P (p/x)^{-2}-b+o(U)\right).
$$
This uses $ng_q(1)=1+o(1)$ uniformly. Substituting $b$ matches
the upper bound. Exponentiating gives (1) since the maximal log ratio
is $O(U/n)=o(1)$ and the quadratic error is $o(U/n)$.

Finally the sum is minimized by protecting the first
$\lfloor\alpha U\rfloor$ primes above $x$, or just all in range
if fewer. For fixed $1\le u<v\le\sqrt2$, the number in $(ux,vx]$
divided by $U$ tends to $v-u$. Thus this deletion within range differs
by $o(U)$ primes from deleting up to $\min(1+\alpha,\sqrt2)x$.
The remaining weighted sum divided by $U$ tends to the stated integral
by upper and lower Riemann sums, proving (2) by uniformity.
