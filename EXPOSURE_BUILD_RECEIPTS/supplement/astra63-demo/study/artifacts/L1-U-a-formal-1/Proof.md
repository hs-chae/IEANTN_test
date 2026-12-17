# Stable improvements to an LCM

Write $L=\operatorname{lcm}(1,\dots,n)$ and $\sigma_a(u)=\sum_{d\mid u} d^a$ for positive integers, so $\sigma=\sigma_1$. Assume the supplied unconditional occupancy statement: each $(y,hy]$ with real $y\ge T$ contains at least $K$ primes, with
$h=101/100$, $K=7$, $T=9968$.

**Conclusion.** For every integer $n\ge T^2$ and any set $S$ of at most **ten** primes (even 2 is allowed), there are at least $100n$ different positive integers $m<L$ preserving all the valuations of $L$ on $S$, simultaneously satisfying
$$
\frac{\sigma(m)}{\sigma(L)}>1+10/n,\qquad
\frac{\sigma_a(m)}{\sigma_a(L)}>1+\frac1{5n^a}\quad(0\le a\le1).
$$

## Transfer rule

Assume the same occupancy statement with arbitrary parameters $h>1,T\ge1,K\ge1$ and protection budget $s\ge0$ (counts integral). Let $S$ be any set of at most $s$ primes and $n$ a positive integer. Choose positive integers $i,j,r,k$ and real bounds $B\ge h^i$, $C\ge h^j$ with
$$
Ki\ge r+s,\quad Kj\ge k+s,\quad
\sqrt n\ge T,\quad \sqrt n>BC.
$$
For $0<\delta<1$ put
$$
M=\frac{\delta n^{k-r/2}}{(s+1)B^r C^k}-2^s.
$$
There are at least $M$ different positive integers $m<L$ preserving the protected valuations, for which, simultaneously for every real $a\ge0$,
$$
\log\frac{\sigma_a(m)}{\sigma_a(L)}
\ge a\log(1-\delta)+r F((B\sqrt n)^{-a})-k G((C/n)^a),
\quad
F(x)=\log(1+x^2/(1+x)),\quad G(x)=\log(1+x).
$$
In particular at $a=1$ the log ratio is at least
$$
\frac1n\left(\frac{r}{B^2(1+n^{-1/2}+n^{-1})}-k C-\frac{n\delta}{1-\delta}\right).
$$

Indeed, by adjoining $i$ consecutive occupancy intervals upwards from $\sqrt n$ and $j$ downwards from $n$ we can take $r$ distinct primes $p$ in $(\sqrt n,B\sqrt n]$ and $k$ distinct primes $q$ in $(n/C,n]$, all outside $S$. The lowest starting point in the second group is at least $n/C>B\sqrt n$. All these primes have exponent one in $L$ by the maximum prime-power description of an LCM. Put $P=\prod p$, $Q=\prod q$, $X=Q/P$. Use
$$
m=(L/Q)P b,\qquad (1-\delta)X\le b<X
$$
for integers $b$ avoiding divisibility by members of $S$. These are distinct, positive, below $L$, and preserve the required exponents. Each product $d$ of a subset of $S$ has a multiple count in this half-open interval differing from $\delta X/d$ by less than one (subtract ceilings). Expanding the product of the nondivisibility indicators gives at least
$\delta X\prod_{\ell\in S}(1-1/\ell)-2^s$ choices. The product is at least $1/(s+1)$ by bounding the $t$-th smallest prime from below by $t+1$. Now $X\ge n^{k-r/2}/(B^r C^k)$.

By unique factorization, $\sigma_a(u)/u^a$ is the product over primes $\ell$ of $\sum_{d=0}^{v_\ell(u)}\ell^{-ad}$. These factors increase with the exponent. Thus before multiplying by $b$ the changes to the log of this product are gains $F(p^{-a})$ and losses $G(q^{-a})$; $b$ can only improve the product. Both functions are increasing on the nonnegative axis, and $m/L\ge1-\delta$. This proves the rule, including the specialization by $z/(1+z)\le\log(1+z)\le z$ for $z\ge0$ (integration), also applied to $z=\delta/(1-\delta)$.

## Numerical specialization

Use
$$
(s,i,j,r,k)=(10,18,11,116,62),\quad
B=1.20,\quad C=1.12,\quad\delta=1/(4n).
$$
All decimals are exact. By powering, $1.01^{18}<1.20$, $1.01^{11}<1.12$ and $B^{116}C^{62}<1.8\cdot10^{12}$. Thus the hypotheses hold and
$$
M>\frac{n^3}{44\cdot1.8\cdot10^{12}}-1024>100n
$$
using $n>99\cdot10^6$. Also $1+n^{-1/2}+n^{-1}<1.001$, $n\delta/(1-\delta)<0.26$, and
$116/(1.44\cdot1.001)-62\cdot1.12-0.26>10$.
Exponentiating gives the ordinary divisor sum assertion.

## A whole interval of weights

Here $0\le a\le1$. Set $x=(B\sqrt n)^{-a}$, $D=B^2 C<1.62$, so that the loss argument is $D^a x^2$. For $0\le x\le1$,
$$
4G(x^2)\le 7F(x).
$$
Indeed the derivative of $7F(x)-4G(x^2)$ has sign given for $x>0$ by
$6-9x-2x^2-x^3$ after removing the positive factor $x/((1+x)(1+x+x^2)(1+x^2))$. This polynomial decreases, so the minimum is at an endpoint, where the inequality follows from equality at zero and $(3/2)^7>2^4$ at one.

For $0\le a\le1/10$, concavity of $G$ and $G(0)=0$ give
$$
G(D^a x^2)\le D^a G(x^2)\le 1.05\cdot(7/4)F(x)
$$
since $1.05^{10}>1.62$. For $1/10\le a\le1$,
$$
G(D^a x^2)\le D^a(1+x+x^2) F(x).
$$
Here we used $F(x)\ge x^2/(1+x+x^2)$. The multiplier is convex in $a$ as a sum of three exponentials. At $1/10$ it is below $1.05(1+0.4+0.16)$ since $0.4^{10}\cdot1.20\cdot9968>1$; at one it is below $1.62\cdot1.001$. Both are below $1.05\cdot(7/4)$.

Hence $116F(x)-62G(D^a x^2)>2F(x)$, and $F(x)\ge n^{-a}/(3B^2)$. The transfer bound exceeds
$(2/(3\cdot1.44)-0.26)n^{-a}>n^{-a}/5$, proving the simultaneous claim by $e^u\ge1+u$.
