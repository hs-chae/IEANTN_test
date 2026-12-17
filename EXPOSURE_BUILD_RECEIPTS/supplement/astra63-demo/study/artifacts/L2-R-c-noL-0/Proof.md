# Many improvements of an LCM with prescribed valuations

Let $L=\operatorname{lcm}(1,\ldots,n)$ and let $\sigma$ sum positive divisors.
Assume the supplied unconditional occupancy result: for every real $y\ge11562$,
$(y,1.01y]$ contains at least nine primes.

**Conclusion.** For every integer $n\ge11562^2$ and any set $S$ of at most nine
primes (even 2 is allowed), there are more than $n^5$ different integers
$$
 (1-1/n)L\le m<L,\qquad v_s(m)=v_s(L)\quad(s\in S),\qquad
 \sigma(m)>(1+37/n)\sigma(L).
$$
For up to 81 primes one still gets more than $n^3$ such integers with 37
replaced by 2. No Riemann hypothesis is needed.

### Transfer theorem

Let $w>1$, $K\ge1$ integral, and suppose $(y,wy]$ contains at least $K$
primes for all real $y\ge T>0$. Write $x=\sqrt n\ge T$, and take integers
$a,b\ge1$, $h\ge0$, with $w^{a+b+2h}<x$. Suppose $s=|S|\le hK$.
Define
$$
 E=\frac{a(a+1)+b(b+1)}2+(a+b)h,\quad
 H=\left(n^{b-a/2}w^{-E}\right)^K,
$$
$$
 G=\frac{\sum_{j=1}^a w^{-2(j+h)}}{1+x^{-1}+x^{-2}}
 -\sum_{j=1}^b w^{j+h}.
$$
For $0\le u<v\le1/2$, at least
$$
 \frac{(v-u)H}{s+1}-2^s
$$
distinct integers in $[(1-v)L,(1-u)L)$ preserve all the indicated
valuations and satisfy
$$
 \log\frac{\sigma(m)}{\sigma(L)}>\frac{KG}n-2v.
$$
In particular any positive lower bound for $KG-2nv$ gives a valid
coefficient in the improvement by $1+c/n$, by $e^t\ge1+t$.

**Proof.** Take the first $aK$ unprotected primes $q$ above $x$ in ascending
order, and the first $bK$ unprotected primes $p$ at or below $n$ in descending
order. Indeed the first $j+h$ successive multiplicative windows of ratio
$w$ from the respective endpoint contain at least $(j+h)K$ primes; these
windows are open on the left and closed on the right, and all left
endpoints are at least $x$ since $n/w^{b+h}>x$. Thus block $j$ of $K$
primes in each list satisfies, respectively,
$$q\le x w^{j+h},\qquad p> n w^{-(j+h)}.$$
The lists are disjoint since $xw^{a+h}<n/w^{b+h}$.
All these primes have exponent one in $L$: the exponent is the largest
$e$ with prime power at most $n$, by the definition of the LCM.

Write $Q=\prod q$, $D=\prod p$, $X=D/Q$. Multiplying the block bounds
gives $X\ge H$. Form $A=LQ/D$, a positive integer. For any positive integer
$z$, the function $F(z)=\sigma(z)/z$ is the product over prime powers
$r^e\parallel z$ of $1+r^{-1}+\cdots+r^{-e}$, by expanding divisors;
in particular it is nondecreasing under divisibility. Hence
$$
 \log\frac{F(A)}{F(L)}
 =\sum_q\log(1+1/(q^2+q))-\sum_p\log(1+1/p)
 >\sum_q\frac1{q^2+q+1}-\sum_p\frac1p\ge KG/n.
$$
Here $t/(1+t)<\log(1+t)<t$ for $t>0$ by integration, and
$q^2+q+1\le q^2(1+1/x+1/x^2)$.

Use $m=At$ for every integer $t\in[(1-v)X,(1-u)X)$ avoiding all primes
in $S$ as factors. These are positive, give different integers in the
specified interval, and introduce no change at the protected primes.
Since $F(m)\ge F(A)$ and $\log(1-v)\ge-2v$ by integration, the
logarithmic claim follows. In the interval for $t$ of length $R=(v-u)X$,
the count of multiples of any positive $d$ differs from $R/d$ by less
than one (subtract ceilings of the divided endpoints). Expanding the
product of the indicators of nondivisibility thus gives at least
$R\prod_{r\in S}(1-1/r)-2^s$ choices. The $i$-th smallest prime of $S$
is at least $i+1$, so the product is at least $1/(s+1)$ by telescoping.
This proves the theorem.

### Explicit constants

Take $w=101/100$, $a=24$, $b=13$, $x\ge10000$, $K\ge9$.
The size condition follows from $w^{55}<2$. Here $H=(n/w^{391+37h})^K$.
The following strict bounds suffice:
 
| $h$ | $G>$ | $w^{391+37h}<$ |
|---|---|---|
| 1 | 4.4 | 71 |
| 9 | 0.52 | 1400 |

For direct rational checks, $(1+1/x+1/x^2)^{-1}>999/1000$;
substitute this lower bound in $G$ and use the two sums
$w^{-2h}(1-w^{-48})/(w^2-1)$ and $w^{h+1}(w^{13}-1)/(w-1)$,
respectively (clear denominators).

With $u=0$, $v=1/n$, the respective coefficients can therefore be
$4.4K-2$ and $0.52K-2$. For $K=9$ they exceed 37 and 2.
The respective counts exceed
$$
 n^8/(10\cdot71^9)-2^9>n^5,\qquad
 n^8/(82\cdot1400^9)-2^{81}>n^3,
$$
by $n\ge10^8$ (in each case the first term exceeds twice the target
and the subtracted term is smaller than the first term divided by two).
This proves the conclusion.

### A sharp asymptotic stability law

How much improvement could even an optimal construction guarantee? Put
$M=x/\log x$, $d=\sqrt2$, $f(t)=t^{-2}-1/2$, and let $B(S)$ be the maximum
of $\log(\sigma(m)/\sigma(L))$ over positive $m<L$ preserving $S$.
As $n\to\infty$, uniformly for $s\le CM$ with any fixed $C\ge0$, this
maximum exists and
$$
 n B(S)=\sum_{x<q\le dx,\ q\notin S} f(q/x)+o(M)                 \tag{1}
$$
with the sum over primes. In particular for each fixed $\rho\ge0$,
$$
 \lim_{n\to\infty}\frac nM\min_{|S|\le\rho M} B(S)
 =\int_{\min(1+\rho,d)}^d f(t)\,dt.
$$
Thus the worst-case leading gain disappears precisely at $\rho=\sqrt2-1$;
this says nothing about disappearance of smaller gains.

We use only the unconditional estimate
$|\vartheta(y)-y|\le1.2323y/\log y$ for $y\ge2$,
where $\vartheta$ sums logs of primes up to $y$
(P. Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. 45 (2018), 227–251, Theorem 4.2, $k=1$).
In particular fixed intervals $(ax,bx]$, $0<a<b$, contain
$(b-a+o(1))M$ primes by subtraction and bounding each log by
$\log x+O(1)$.

For the upper bound put $\lambda=1/((n+1)\log n)$. Since $m<L$,
$$
 \log(\sigma(m)/\sigma(L))
 \le \log(F(m)/F(L))-\lambda\log(m/L).
$$
In this last difference charge $\lambda\log p$ per added exponent and
refund it per removed exponent. Removing exponent level $j$ (from $j$
to $j-1$) loses in $\log F$ the amount
$$
 \log(1-p^{-j-1})-\log(1-p^{-j})\ge (1-1/p)p^{-j}.
$$
For $j\ge2$ removed from $L$, this is at least $1/(2n)$ and
$p\le x$, covering the refund. For $j=1$ it is
$\log(1+1/p)\ge1/(p+1)$, again sufficient.
For $p>n$, additions gain at most $1/p$ each before charge,
by the geometric sum for $F$ (each new term is at most $1/p$),
so cannot help.

For $p\le n$ with starting exponent $e$, all possible additions together
gain before charge at most $-\log(1-p^{-e-1})\le2p^{-e-1}$.
For $p\le n^{2/5}$ this totals at most $2n^{2/5}/n$, and for
$n^{2/5}<p\le x$ it totals $O(n^{-4/5})$ by summing
$2p^{-3}$ even over integers (integral comparison). Both are $o(M/n)$.
For $x<p\le n$, levels beyond the second similarly total
$O(x^{-2})=o(M/n)$. The second level alone nets
$$
 \log(1+1/(p^2+p))-\lambda\log p\le p^{-2}-1/(2(n+1)).
$$
Its positive part is bounded by $\max(f(p/x),0)/n+O(n^{-2})$.
Summing even $n$ such errors is harmless, and protected primes
contribute nothing. This proves the upper estimate.

Conversely use all primes counted in (1) as the factors of $Q$, say
$k=O(M)$ of them. For $D$ multiply distinct unprotected primes in
$(n(1-1/\sqrt{\log n}),n]$ until first reaching
$$
 Qn(s+1)2^{s+1}.
$$
Their available log sum is asymptotic to $n/\sqrt{\log n}$ by the cited
estimate, since exclusion costs at most $s\log n=O(x)$.
The required log is $O(x)$ and overshoot in log at most $\log n$.
Thus $\log D=k\log x+O(M+\log n)$, so $D$ has $k/2+o(M)$ factors,
all uniformly asymptotic to $n$ and disjoint from $Q$ for large $n$.
The same counting argument with $X=D/Q$, $u=0,v=1/n$ gives at least
$2^s$ choices of multiplier. As above each yields log improvement at least
$$
 \sum_{q\mid Q,\ q\text{ prime}}1/(q^2+q+1)
 - (k/2+o(M))/n -2/n,
$$
which gives the matching lower estimate since $1/(q^2+q+1)=1/q^2+O(x^{-3})$.

Finally the smallest leading sum deletes the first $\lfloor\rho M\rfloor$
primes in the interval or all if fewer, since $f$ decreases there.
This differs in at most $o(M)$ deletions from cutting at
$\min(1+\rho,d)x$ by the fixed-interval count. On the remaining
interval the normalized sum tends to the integral: bound $f$ above
and below on each part of a fixed partition, apply that count, then
let the mesh tend to zero. Uniformity of (1) completes the proof.
