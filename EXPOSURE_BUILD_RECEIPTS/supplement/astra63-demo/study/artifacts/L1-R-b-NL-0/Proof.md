# Improving the divisor sum below an LCM with frozen exponents

Write $L=\operatorname{lcm}(1,\ldots,n)$, $x=\sqrt n$, and let $\sigma$
sum positive divisors. All results are unconditional. We use the granted
input that $(y,1.01y]$ contains at least seven primes for every real
$y\ge9968$.

## Finite transfer theorem

More generally suppose that $(y,by]$ contains at least $K$ primes for
$y\ge T$, with $b>1$, $T\ge2$. Take integers $K>0$, $s\ge0$. Let $n$ be a positive integer, $x\ge T$, and
freeze any set $S$ of at most $s$ primes (even 2 is allowed).
Take positive integers $u,v,h,r$ with
$$
 B=b^u,\quad C=b^v,\quad BC<x,\qquad
 h\le Ku-s,\quad r\le Kv-s .
$$
Put
$$
 W=\frac{(n/C)^r}{(Bx)^h},\qquad
 H=\frac{h}{B^2+B/x},\qquad D=(s+1)(2^s+K(u+v)),\qquad E=\frac{D n}{W}.
$$
If $D\le x$ and $E<n$, there are at least
$$
 {Ku-s\choose h}{Kv-s\choose r}
$$
distinct integers $0<m<L$ preserving every $v_p(L)$ for $p\in S$
and satisfying
$$
 \frac{\sigma(m)}{\sigma(L)}>1+\frac{c}{n},\qquad
 c= H-rC-E-\frac{(E+rC)H}{n}
$$
provided $c\ge0$.

To prove this, take $h$ primes from $(x,Bx]$ and $r$ from $(n/C,n]$,
avoiding $S$, and denote their respective products by $P,Q$.
Use fixed pools of exactly $Ku-s,Kv-s$ available primes, respectively.
Consecutive multiplicative blocks supply the stated counts since
$n/C>Bx$. These disjoint primes all have exponent one in $L$:
the exponent at any prime is the number of its positive powers at most $n$.

For $Z=Q/P\ge W>D$ there is a positive
integer $t$ in $[Z-D,Z)$ coprime to all members of $S$ and both pools.
Indeed inclusion-exclusion gives a count avoiding $S$ strictly greater than
$D\prod_{p\in S}(1-1/p)-2^{|S|}\ge D/(s+1)-2^s$,
since each multiple count has error strictly less than one and the
$i$th smallest protected prime is at least $i+1$. Each pool prime
excludes at most one integer because it exceeds $D$.
Set $m=(L/Q)Pt$. Then $1-E/n\le m/L<1$, with the required
valuations. The exponents on the pools identify both choices, proving
distinctness.

The function $F(a)=\sigma(a)/a$ is multiplicative, by unique
factorization, with local factors $1+p^{-1}+\cdots+p^{-k}$ at
exponent $k$, hence never decreases under multiplication by an integer.
Raising a chosen prime $p$ from exponent one to two multiplies $F$
by $1+1/(p^2+p)$, and removing $q$ costs a divisor $1+1/q$.
Consequently
$$
 \frac{\sigma(m)}{\sigma(L)}
 \ge (1-E/n)(1+H/n)(1-rC/n),
$$
using $(1+z)^{-r}\ge1-rz$ for $z\ge0$ (convexity), since $rC<n$
by $c\ge0$. Expanding proves the claim, with a strictly positive
discarded term $ErC(1+H/n)/n^2$.

In particular take
$$
 (b,K,T)=(1.01,7,9968),\quad
 (s,u,v,h,r)=(4,7,4,39,21).
$$
Then $D=465$, $BC<x$, $B<1.073$, $C<1.041$, and
$E=465 b^{357}/x<1.69$ since $b^{357}<36$ (by powering).
Thus $33.8<H<39$, $rC<21.87$, $(E+rC)H/n<0.001$, so
**$c=10.2$ works**, with multiplicity at least
$\binom{45}{39}\binom{24}{21}$.

## A sharp asymptotic protection law

Let $\ell=\log x$, $d=\sqrt2$, $w(z)=z^{-2}-1/2$, and let $M(S)$
be the maximum of $\log(\sigma(m)/\sigma(L))$ under the same
size and valuation constraints. For every fixed real $A\ge0$,
uniformly for $|S|\le A x/\ell$ as $n\to\infty$,
$$
 M(S)=\frac1n\sum_{\substack{x<p\le dx\\p\notin S}}w(p/x)
       +O_A(1/(x\ell^2)).
 \tag{1}
$$
Here and below $p,q$ index primes. In particular
$$
 \min_{|S|\le A x/\ell}M(S)
 =\frac{1}{x\ell}\int_{\min(1+A,d)}^d w(z)\,dz
 +O_A(1/(x\ell^2)).
 \tag{2}
$$
This also holds restricting the minimum to odd primes as protections.
Thus the leading unprotected constant $3/2-\sqrt2$ persists for
any fixed number of protections; at $A=\sqrt2-1$ the worst-case
leading term vanishes.

We use only the estimate $\theta(y)=\sum_{p\le y}\log p
=y+O(y/\log^2 y)$ from P. Dusart, “Explicit estimates of some
functions over primes”, Ramanujan J. 45 (2018), 227–251, Theorem 4.2
($k=2$). In particular for $1\le z\le d$ the count in $(x,zx]$
is $(z-1)x/\ell+O(x/\ell^2)$ by bounding each log between
$\ell$ and $\ell+\log d$.

**Upper bound.** Put $\lambda=1/(n\log n)$. For $m<L$ we have
$$
 \log\frac{\sigma(m)}{\sigma(L)}
 \le \log\frac{F(m)}{F(L)}-\lambda\log(m/L).
$$
Each step adding the $k$th copy of $p$ on the right contributes
$$
 a(p,k)=\log(1+1/(p+\cdots+p^k))-\lambda\log p ,
$$
and removal contributes its negative. We may bound above by summing
positive contributions alone.

For removals ($p^k\le n$), the log in this formula is at least
$1/(1+p+\cdots+p^k)\ge (1-1/p)/n$, by integration or
$\log(1+t)\ge t/(1+t)$. Thus all positive removal contributions
sum to $O((\log n)^2/n)$ by summing $1/(pn)$ with at most
$\log n/\log 2$ copies and bounding the harmonic sum.

For additions ($p^k>n$), $k=1$ contributes negatively; for $k\ge3$
and $p\le n^{1/3}$ the sum per prime is at most $2/n$ by the
geometric tail of $p^{-k}$ starting at the first eligible power.
For larger $p$ these $k\ge3$ terms total at most
$\sum_{j>n^{1/3}}2/j^3=O(n^{-2/3})$ over integers $j$.
For $k=2$ we need $p>x$, and $a(p,2)\le w(p/x)/n$, positive
only possibly for $p<dx$. Protected primes cannot contribute.
This proves the upper estimate in (1).

**Matching construction.** Let $P$ be the product over the $h$ primes
in (1), so $h\le x/\ell$ for large $x$. Put
$$
 r=\lceil h/2+(A+3)x/\ell^2\rceil .
$$
Form $Q$ from $r$ distinct primes outside $S$ in
$((1-1/\ell)n,n]$. Indeed the $\theta$ estimate gives log mass
$n/\ell+O(n/\ell^2)$ there, hence enough primes even after exclusions.
For large $x$, $r\le x/\ell$, and
$$
 \log Z=\log(Q/P)\ge(2r-h)\ell-2r/\ell-h\log d
 \ge (2A+4)x/\ell .
$$
The inclusion-exclusion argument above, now avoiding only $S$, gives
a coprime filler $t$ in $[Z-4^{|S|},Z)$ since
$4^{|S|}2^{-|S|}=2^{|S|}$. Thus $m=(L/Q)Pt$ is admissible
even if $h=0$, and $\log(m/L)\ge-2e^{-4x/\ell}$ for large $x$.
By monotonicity under filling,
$$
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(m/L)+\sum_{p\mid P}(p^{-2}+O(p^{-3}))
       -\frac{r}{n(1-1/\ell)} ,
$$
using $t'-t'^2/2\le\log(1+t')\le t'$ for $t'\ge0$ on the local
ratios. Since $r=h/2+O_A(x/\ell^2)$ this proves (1).

Finally the sum is minimized by protecting the smallest eligible primes
first, since $w$ decreases. With $a=\min(1+A,d)$ the resulting
deleted segment differs from $(x,ax]$ by $O(x/\ell^2)$ primes
by the count estimate (including rounding). The sum of $w(p/x)$
on $(ax,dx]$ equals $(x/\ell)\int_a^d w(z)\,dz+O(x/\ell^2)$:
write $w(p/x)=\int_{p/x}^d 2z^{-3}dz$ and insert the count for
$(ax,zx]$ under the integral. Uniformity in (1) now gives (2).
No Riemann hypothesis is needed.
