# Stability of divisor-sum improvements under protected valuations

Write $\sigma_a(N)=\sum_{d\mid N}d^a$ for positive divisors, and $\sigma=\sigma_1$.
We use the given unconditional input: for every real $y\ge9968$ the interval
$(y,1.01y]$ contains at least seven distinct primes.

**Result.** Let $n\ge9968^2$ be integral, $L=\operatorname{lcm}(1,\ldots,n)$,
and let $S$ contain at most four primes, possibly including 2. In **every**
open interval of length $n^{-4}$ contained in $(1-1/n,1)$ there is a ratio
$m/L$ with $m$ a positive integer satisfying
$$v_s(m)=v_s(L)\quad(s\in S),\qquad
\sigma(m)>(1+15/n)\sigma(L).$$
Thus there are at least $n^3$ distinct witnesses. In the last $n^2$ intervals
of the equal subdivision (taking interiors), the same witnesses satisfy, simultaneously,
$$\sigma_a(m)>(1+\tfrac12 n^{-a})\sigma_a(L)
\qquad(1/2\le a\le2).$$

## Parameter theorem

Here are explicit rules for changing occupancy, protection, location and gain.
Let $K$ be a positive integer and $k$ a nonnegative integer.
Assume at least $K$ primes in $(y,by]$ for all real $y\ge T$, $b>1$.
Take positive integers $n,r,t,h$, put $x=\sqrt n\ge\max(T,2)$,
and allow at most $k$ protected primes. Let $\ell_i$ be the $i$-th odd prime.
Choose $h$ with
$$\sum_{i=1}^k\lceil h/\ell_i\rceil<h.$$
Alternatively, for unrestricted $k$ one may take $h=4^k+1$.
Set $j_i=\lceil(i+k)/K\rceil$, $J=j_r$, $H=j_t$ and require
$b^{J+H}<x$. Define
$$D=n^{t-r/2} b^{-rJ-tH},\quad
G_a=\frac{\sum_{i=1}^r b^{-2aj_i}}{1+x^{-a}},\qquad
B_a=t b^{aH}.$$
For $0<d<1$, every open interval in $(1-d,1)$ of length $w$ with
$wD>2h$ contains a ratio $m/L$ preserving all the indicated valuations and satisfying
$$\frac{\sigma_a(m)}{\sigma_a(L)}>
(1-d)^a(1+G_a n^{-a})(1-B_a n^{-a})$$
for all real $a>0$ with $B_a n^{-a}<1$.
In particular one can take any gain coefficient $c$ for which the right side
is at least $1+c n^{-a}$.

**Proof.** Use the $J$ consecutive bands $(xb^{j-1},xb^j]$ and the $H$
bands $(n/b^j,n/b^{j-1}]$, starting at $j=1$. All lower endpoints are at
least $x$ and the two groups are separated by $xb^J<n/b^H$.
Discard protected primes. Choose the first $r$ primes $p_i$ in increasing order
from the lower group and the first $t$ primes $q_i$ in decreasing order from
the upper. Indeed after $j$ bands in either direction at least $Kj-k$ remain;
in particular $p_i\le xb^{j_i}$ and $q_i> n/b^H$.
All chosen primes occur to exponent exactly one in $L$, since they are
at most $n$ but their squares exceed $n$.

Let $P=\prod p_i$, $Q=\prod q_i$. Then $X=Q/P\ge D$. Multiply the requested
interval by $X$. Its length exceeds $2h$, so it contains $2h$ consecutive
positive integers (start at the floor of the left endpoint plus one).
Among the $h$ odd ones each protected odd prime $s$ rules out at most
$\lceil h/s\rceil$, since in steps of two its multiples occur every $s$ steps.
In sorted order these primes are at least the corresponding $\ell_i$;
thus some odd integer $u$ survives under the ceiling condition.
For the alternative choice, let $A$ consist of the protected odd primes.
For each subset of $A$, the count of odd candidates divisible by its product
$e$ differs from $h/e$ by less than one (again two is invertible modulo $e$,
with the empty subset counted exactly). Expanding the product of the
indicators of nondivisibility gives a survivor count at least
$h\prod_{s\in A}(1-1/s)-2^k\ge h2^{-k}-2^k>0$.
Put
$$m=(L/Q)Pu.$$
This gives exactly the ratio $u/X$, and none of $P,Q,u$ changes a protected
valuation.

By unique factorization $F_a(N)=\sigma_a(N)/N^a=\sum_{d\mid N} d^{-a}$
is the product of the local geometric sums, hence increases weakly under
divisibility. Ignore the factor $u$ for this normalized function. Relative
to $L$, increasing the $p_i$ exponents to two and removing the $q_i$ gives
$$\frac{F_a(m)}{F_a(L)}\ge
\prod_i\left(1+\frac{p_i^{-2a}}{1+p_i^{-a}}\right)
\prod_i(1+q_i^{-a})^{-1}
\ge(1+G_a n^{-a})(1-B_a n^{-a}).$$
Indeed the positive increments add as a lower bound beyond one, and the
losses $1-(1+q_i^{-a})^{-1}\le q_i^{-a}$ sum to an upper bound for the
total loss by induction. Multiplying by $(m/L)^a$ proves the theorem.
Nothing else about $L$ was needed: any positive base integer with exponent
one at the chosen primes works in its place.

## Numerical application

Use $K=7,T=9968,b=101/100,k=4,h=30,r=80,t=45$. The ceiling sum is
$10+6+5+3=24$. We have $J=12,H=7$, $b^{19}<2$, and
$$D=n^5/b^{1275}>n^5/400000,\qquad n^{-4}D>60.$$
The first 38 lower primes have $j_i\le6$. For $1/2\le a\le2$,
$1+x^{-a}<1.011$, since $9968\cdot(11/1000)^2>1$.
Consequently
$$G_a\ge\frac{38 b^{-12a}+42 b^{-24a}}{1.011}.$$
At $a=1$ this last bound exceeds 66 and $B_1<49$; at $a=2$ it exceeds 55
and $B_2<52$, so the latter pair of estimates works throughout the range.
All decimal comparisons here are rational, obtainable by clearing denominators.

First take $d=1/n$, $z=1/n$. The ratio for $a=1$ exceeds
$$(1-z)(1+66z)(1-49z)\ge1+16z-3300z^2>1+15z.$$
Next for intervals inside $(1-n^{-2},1)$ use $d=n^{-2}$ (the construction
does not depend on $d$). Put $z=n^{-a}\le1/9968$. Then
$(1-d)^a\ge(1-d)^2\ge1-2z$, so the ratio exceeds
$$(1-2z)(1+55z)(1-52z)\ge1+z-2866z^2>1+z/2.$$
The same $m$ works for both comparisons there. Disjoint interiors give
the asserted counts.
