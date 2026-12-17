# Protected improvements of the LCM

Write $L=\operatorname{lcm}(1,\ldots,n)$, $x=\sqrt n$ and
$\sigma(u)=\sum_{d\mid u}d$ (positive divisors).
We use the granted unconditional input: for every real $y\ge11562$,
$(y,1.01y]$ contains at least nine primes.

**Conclusion.** For every integer $n\ge11562^2$ and any set of at most
**nine** primes (even 2 is allowed), there are more than $n^2/64^3$
distinct integers $0<m<L$ preserving all the specified prime valuations
of $L$ and satisfying
$$\sigma(m)>(1+9/n)\sigma(L).$$

## Transfer theorem

Let $r,d>1$, $T\ge1$, and $K,j$ be positive integers. Suppose
$(y,ry]$ contains at least $K$ primes for every real $y\ge T$.
Take $x\ge\max(T,d^2)$ with $r^j\le d$.
Then each window
$$ (x,dx],\qquad (n/d,n] $$
contains at least $jK$ primes: concatenate $j$ half-open intervals
of ratio $r$ starting at the respective left endpoint, both at least $T$.
One can instead assume directly the two window counts (at least $H$
each), retaining $x\ge d^2$ but dropping the occupancy hypothesis;
otherwise put $H=jK$.

For nonnegative integers $a,b,t$ with $b>0$ and $\max(a,b)+t\le H$, put
$$ A=\frac{a}{d(d+1/x)},\qquad B=bd,\qquad
D=\frac{n^b}{x^a d^{a+b}}.$$
Choose $0<e<n$ with $B<n$. If
$$ (1-e/n)(1+A/n)(1-B/n)\ge 1+c/n, $$
then for any set $S$ of at most $t$ primes there are **more than**
$$ \frac{eD}{n\,2^t}-2^t $$
distinct positive integers $m<L$ preserving the valuations on $S$
and satisfying $\sigma(m)>(1+c/n)\sigma(L)$.

Indeed, choose products $P,Q$ of respectively $a,b$ distinct primes
outside $S$ in the first and second windows. The windows are disjoint,
and all these primes have exponent exactly one in $L$, since they
exceed $x$ but not $n$. Set $R=Q/P\ge D$.
Use every integer $k$ in $[(1-e/n)R,R)$ coprime to all primes of $S$.
For each positive integer $u$, the count of multiples of $u$ differs
from $eR/(nu)$ by strictly less than one, by subtracting the ceilings
of the two endpoints divided by $u$. By inclusion-exclusion over all
subsets of $S$, the count of usable integers exceeds
$$ (eR/n)\prod_{s\in S}(1-1/s)-2^{|S|}, $$
which suffices as each factor is at least $1/2$.

Take $m=(L/Q)Pk$; these integers are distinct, preserve all specified
valuations and have $1-e/n\le m/L<1$.
The normalized sum $F(u)=\sigma(u)/u=\sum_{d\mid u}1/d$
is nondecreasing under divisibility and factors by unique factorization
into prime-power sums. Raising a selected $p\mid P$ to exponent two
multiplies $F$ by $1+1/(p(p+1))\ge1+A/(an)$ if $a>0$.
Deleting $q\mid Q$ multiplies it by $1-1/(q+1)>1-d/n$.
Consequently
$$ F(m)/F(L)\ge F((L/Q)P)/F(L)>(1+A/n)(1-B/n) $$
by multiplying the gains and losses separately (the bounds
$(1+z)^i\ge1+iz$ for $z\ge-1$ follow by induction; $b>0$ gives
strictness). Multiplying by $m/L$ proves the claim.

## A scalable choice

Suppose $x\ge11562$, $d=1.06$ and $H\ge15h$ for an integer
$3\le h\le x$. We can protect $3h$ primes, obtain $c=3h$ and
give more than $n^{h-1}/64^h$ witnesses.
Indeed use $a=12h,b=7h,t=3h,e=1/4$.
Then $10.6h<A<12h$ since $d(d+1/x)<1.13$, and
$B=7.42h<n$. The product in the criterion is at least
$$ (1+A/n)(1-(B+e)/n)
=1+\frac{A-B-e-A(B+e)/n}{n}. $$
Here $A(B+e)/n<96h^2/n<h/100$, so the numerator exceeds $3h$.
Also $D=(n/d^{19})^h>(n/4)^h$ by integer powering.
Thus the count exceeds $n^{h-1}/(4\cdot32^h)-8^h$.
The first term is at least twice the promised bound, which itself
exceeds $8^h$ since $n^{h-1}\ge x^h>512^h$.

For the conclusion take $h=3$: the supplied input gives $H=45$
using $j=5$, since $1.01^5<1.06$.

## Further consequence: growing protection and gain

Throughout the same range one can in fact use
$$ h=\max\{3,\lfloor x/(500\log x)\rfloor\} $$
in the scalable conclusion (natural logarithms).
For this strengthening only, use P. Dusart, *Explicit estimates of some
functions over primes*, Ramanujan J. 45 (2018), 227–251,
Corollary 5.3, (5.5): $z/(\log z-1)\le\pi(z)$ for $z\ge5393$
and $\pi(z)\le z/(\log z-1.112)$ for $z>\exp(1.112)$,
where $\pi$ counts primes up to and including its argument.
For $y\ge11562$ put $u=\log y>9$ (e.g. the factorial series gives
$\exp(1)<2.75$). Using $\log d<0.06$ gives
$$ \pi(dy)-\pi(y)>
y\frac{0.06u-0.23872}{(u-0.94)(u-1.112)}
>0.03y/u. $$
Since $y/\log y$ increases here, both windows have at least
$15\lfloor x/(500\log x)\rfloor$ primes; combine with the given
input for the minimum choice $h=3$. This proves the extension.
