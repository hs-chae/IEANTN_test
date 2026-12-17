# Protected improvements to the divisor sum of an initial LCM

Write $L=L(n)=\operatorname{lcm}(1,\ldots,n)$, with $n$ a positive integer.
We use the **given occupancy theorem**: for every real $y\ge9968$,
$(y,1.01y]$ contains at least seven primes. This is the only external
number-theoretic input (taken as supplied, including its finite range).

**Results.** For $n\ge9968^2$ and any set $S$ of at most four odd primes,
there is a positive integer $m<L$ with
$$
 v_s(m)=v_s(L)\quad(s\in S),\qquad
 \sigma(m)>(1+0.36/n)\sigma(L).
$$
At coefficient $0.26$ there are at least **245** distinct such integers.
Also, for any fixed nonnegative integer $h$ and real $c>0$, for all
sufficiently large $n$ the conclusion with coefficient $c$ holds for
every set of at most $h$ primes, **even allowing 2**, with multiplicity
tending uniformly to infinity.

## Transfer theorem

Let $R>1$, $T>0$, and suppose every $(y,Ry]$ for $y\ge T$ contains
at least $K$ primes. Put $x=\sqrt n\ge T$, with $T>R^2$.
Take a positive integer $B$ whose prime factors are below $T$ and
outside the finite prime set $S$. Select pools $U,V$ of $K$ primes
each from
$$
 (x,Rx],\qquad (n/R,n]
$$
respectively. These exist and are disjoint since $n/R>Rx$.
Put $u=|U\setminus S|$, $v=|V\setminus S|$ and require $u,v\ge3$.

Take positive integers $d,w$ such that every block of $d$ consecutive
integers contains at least $w$ integers avoiding divisibility by $S$.
For a switch $j=0$ or $1$, put
$$
 W=w-2jK\lceil d/T\rceil>0,\quad
 A=\frac{3}{R^2+R/T}+\sum_{\ell^e\parallel B,\ e>0}
 \frac{1-\ell^{-e}}{\ell},\quad
 D=\frac{BdR^6}{T},\quad H=D+3R,
$$
where the sum is over primes with their exact exponents. If
$$
 C=A-H-AH/T^2>0,
$$
then the protected conclusion holds with coefficient $C$ and multiplicity
at least $W$ for $j=0$, or $W\binom u3\binom v3$ for $j=1$.
Only the two indicated occupancy windows are actually needed.

**Proof.** Take triples from the two pools outside $S$, writing $P,Q$
for their respective products. Use the last $d$ integers strictly below
$z=Q/(BP)$. Since $P\le R^3 x^3$ and $Q>n^3/R^3$,
$$
 d/z<D/n.
$$
The condition on $C$ gives $H<T^2$, so the block is positive.
If $j=1$, additionally exclude all multiples of primes in either
pool, losing at most $2K\lceil d/T\rceil$ by spacing.
Each of the at least $W$ choices $a$ remaining yields
$$
 m=(L/Q)BPa,\qquad 1-D/n<m/L=a/z<1.
$$
This is integral, with all protected valuations unchanged, even at
primes exceeding $n$. For fixed triples it determines $a$; for $j=1$
the changes in valuations on the pools identify both triples (precisely
$+1$ and $-1$ on the selected primes, zero otherwise).

By unique factorization,
$f(t)=\sigma(t)/t=\prod_{p^k\parallel t}(1+p^{-1}+\cdots+p^{-k})$
is nondecreasing under divisibility. In $L$ each prime $p\le n$
has exponent the largest $k$ with $p^k\le n$, hence all pool exponents
are one. Passing from $L$ to $m$ costs at worst
$\prod_{q\mid Q}(1+1/q)^{-1}\ge 1-3R/n$ in $f$, by
$1/(1+t)\ge1-t$ for $t\ge0$ and multiplication of the positive
lower bounds $1-R/n$ (prime indices throughout).
Each $p\mid P$ gains a factor at least
$$
 1+1/[p(p+1)]\ge 1+1/[n(R^2+R/T)].
$$
At each $\ell^e\parallel B$, with $k=v_\ell(L)$, the gain is at least
$$
 \frac{1-\ell^{-k-1-e}}{1-\ell^{-k-1}}
 =1+\frac{1-\ell^{-e}}{\ell^{k+1}-1}
 \ge 1+\frac{1-\ell^{-e}}{\ell n}.
$$
Thus the gains multiply to at least $1+A/n$, regardless of any extra
factors in $a$. Consequently
$$
 \frac{\sigma(m)}{\sigma(L)}
 >(1-H/n)(1+A/n)
 =1+(A-H-AH/n)/n\ge1+C/n.
$$
This proves the transfer.

## Explicit instances

For $R=101/100,T=9968,K=7$, sort the protected odd primes.
They are bounded below in order by $3,5,7,11$, truncating for fewer
primes. By spacing we may use
$w=d-\lceil d/3\rceil-\lceil d/5\rceil-\lceil d/7\rceil-\lceil d/11\rceil$.
Here are rational bounds by substitution (all decimals exact):
 
| $B$ | $d$ | $j$ | $w$ | $W$ | $A>$ | $H<$ |
|---|---|---|---|---|---|---|
|16|9|0|1|1|3.409|3.046|
|8|100|1|21|7|3.378|3.116|

In both rows $A,H<4$, so $AH/T^2<0.000001$.
Since $u,v\ge3$ and $u+v\ge10$, the binomial product is at least
35: up to order the minimal pairs are $(3,7),(4,6),(5,5)$.
This proves both numerical claims.

## Arbitrary protection and gain eventually

Fix $h,c$ as above and a desired positive integer multiplicity $b$.
Put $r=h+1$, $R=1.01^r$. Every $(y,Ry]$ with $y\ge9968$
contains at least $K=7r$ primes by concatenating $r$ half-open windows
of ratio $1.01$. Thus $u,v\ge K-h\ge3$.
Choose an integer $F\ge2$ with
$\sum_{p\le F}1/p>2(c+3R+2)+h$.
Such $F$ exists: the harmonic sum to $F$ is unbounded by grouping
dyadically and is bounded above by $\prod_{p\le F}(1-1/p)^{-1}$
by geometric expansion, whose logarithm is at most
$\sum_{p\le F}2/p$ by $\log(1+t)\le t$ for $t\ge0$.
Let $M=\prod_{p\le F}p$, and take $B$ to be the product omitting
protected primes. Its contribution to $A$ exceeds $c+3R+2$ since
$1-1/p\ge1/2$ and the omitted reciprocal sum is at most $h$.

In any length $d$ block, inclusion-exclusion gives
at least $d\prod_{s\in S}(1-1/s)-2^h\ge d/2^h-2^h$
admissible integers: the count of multiples of each subset product
differs from $d$ divided by that product by at most one.
Use $d=2^h(b+2^h)$, $w=b$, $j=0$.
Choose $T\ge9968$ greater than $F,R^2,MdR^6$ and
$\sqrt{(3+F)(1+3R)}$. Then $D<1$, $A\le3+F$ and $AH/T^2<1$,
giving $C>c$ for every $n\ge T^2$, uniformly as asserted.
