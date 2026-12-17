# Protected improvements of a least common multiple

Write $L=L_n=\operatorname{lcm}(1,\ldots,n)$, and let $\sigma$ sum positive divisors.
Assume the granted occupancy statement: for all real $y\ge T$ there are at least $K$ primes in $(y,Ry]$, with $R>1$, $K$ a positive integer. Its unconditional instance here is $(T,K,R)=(9968,7,1.01)$.

## Transfer theorem

Let $n\ge4$ be integral, $\sqrt n\ge T$, and allow any set $S$ of at most $h$ primes, even including 2. Here $h$ is a nonnegative integer. Choose positive integers $a,b$ and put
$$
 u_i=\lceil(i+h)/K\rceil,\qquad
 R^{u_a}<\sqrt n,\quad R^{u_b}\le\sqrt n
$$
where the last two inequalities are required. Define
$$
 D=n^{b-a/2}R^{-\sum_{i=1}^a u_i-\sum_{i=1}^b u_i},\quad
 G=\frac{\sum_{i=1}^a R^{-2u_i}}{1+1/\sqrt n+1/n}-\sum_{i=1}^b R^{u_i}.
$$
For any $0<d<n$, $c>0$ with
$$G-d/(1-d/n)\ge c,$$
there are at least
$$
 \frac{dD}{n(h+1)}-2^h
$$
distinct positive integers $m<L$ with $v_s(m)=v_s(L)$ for every $s\in S$ and $\sigma(m)>(1+c/n)\sigma(L)$.

Indeed choose $a$ distinct primes $p_i$ outside $S$ just above $\sqrt n$, in increasing order, and $b$ distinct primes $q_i$ outside $S$ at or below $n$, in decreasing order, taking the closest available in each case. Then
$$\sqrt n<p_i\le\sqrt n R^{u_i},\qquad nR^{-u_i}<q_i\le n.$$
Each assertion follows by stacking $u_i$ adjacent occupancy intervals forward from $\sqrt n$ or backward from $n$, since the lowest backward endpoint is at least $\sqrt n$. All these primes occur exactly once in $L$ by the maximal-prime-power description of an lcm. The lists need not be disjoint.

Set $P=\prod p_i$, $Q=\prod q_i$, $X=Q/P\ge D$.
For every integer $z\in[(1-d/n)X,X)$ divisible by no member of $S$, take
$$m=(L/Q)Pz.$$
These integers have the required size and valuations and are distinct. By inclusion-exclusion the number of such $z$ is at least
$(dX/n)\prod_{s\in S}(1-1/s)-2^h$, since the count of multiples in a half-open interval differs from length divided by modulus by at most one. The product is at least $1/(h+1)$ since the $j$-th smallest member of $S$ is at least $j+1$, giving a telescoping lower bound.

Write $F(t)=\sigma(t)/t=\sum_{e\mid t}1/e$, nondecreasing under divisibility and multiplicative on coprime factors by unique factorization. Removing the $q_i$ costs $\sum_i\log(1+1/q_i)$ in $\log F$, at most $\sum_i R^{u_i}/n$. Multiplying by $p_i$ then gains at least $\log(1+1/(p_i^2+p_i))$ (if previously removed the gain is larger). This last expression is at least $1/(p_i^2+p_i+1)$. 
Thus it is at least $R^{-2u_i}/[n(1+1/\sqrt n+1/n)]$, and multiplying by $z$ cannot decrease $F$. Using $t/(1+t)\le\log(1+t)\le t$ for $t>-1$ (by integration),
$$
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(1-d/n)+G/n\ge c/n.
$$
Exponentiating proves the assertion, strictly since $c>0$.

## Uniform application

For the stated unconditional instance take $h=7$, $a=168$, $b=91$, $d=1$. Thus the $u_i$ fill seven copies each of 2 through 25 or 2 through 14 respectively. We have $R^{25}<2$, and $\sum_{1}^a u_i+\sum_{1}^b u_i=2996$.
Now $R^{100}<3$ gives $R^{2996}<3^{30}<n^2$. Hence $D>n^5$.
Specifically, with $x=R^{-2}$, the two sums in $G$ before scaling satisfy
$$
 7x^2(1-x^{24})/(1-x)>129.64,\qquad
 7R^2(R^{13}-1)/(R-1)<98.61
$$
by clearing denominators. Hence
$G-1/(1-1/n)>129.64/1.00011-98.61-1.00001>30$.
Consequently for every $n\ge9968^2$, even for seven arbitrary protected primes, **$c=30$** works with more than $n^4/8-128$ witnesses. RH is not needed.

## Further consequence: the asymptotically optimal gain

Put $B=\sqrt n/\log n$, and fix any $C>0$. Uniformly for $|S|\le CB$, let $M(n,S)$ be the maximum of $\sigma(m)/\sigma(L)$ under the size and valuation constraints (the set is nonempty for all sufficiently large $n$ as shown below). Then
$$
 n\log M(n,S)=
 \sum_{\substack{\sqrt n<p\le\sqrt{2n}\\p\notin S}}
 (n/p^2-1/2)+O_C(B/\log n),
$$
summing over primes. In particular the same formula holds for $n(M(n,S)-1)$ by Taylor expansion, since the main term is $O(B)$.

Here the only extra input is the unconditional
$\pi(x)=(x/\log x)(1+1/\log x+O(1/\log^2 x))$
from P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Theorem 5.1 ($x\ge4\cdot10^9$). In particular there are $O(B)$ primes up to $2\sqrt n$, and
$$\pi(n)-\pi(n(1-1/\log n))\sim n/\log^2 n$$
by subtraction, using $\log(1-1/\log n)=O(1/\log n)$.

For an upper bound, price size by $\epsilon=1/((n+1)\log n)$. Then
$$
 \log(\sigma(m)/\sigma(L))\le
 \log(F(m)/F(L))-\epsilon\log(m/L).
$$
An increment from exponent $j-1$ to $j$ contributes to this last objective
$$
 H(p,j)=\log(1+(1-1/p)/(p^j-1))-\epsilon\log p.
$$
This decreases with $j$. If $p^j\le n$, it is nonnegative: for $p\le\sqrt n$ the log term is at least $(1-1/p)/(p^j-1/p)\ge1/(2n)$, while otherwise $j=1$ and the term is at least $1/(n+1)$. Hence removals cannot help. For $p>n$, even $H(p,1)\le0$, since $1/p\le1/(n+1)$.

For $p\le\sqrt n$ with $k=v_p(L)$ the entire possible upward improvement is bounded by
$-\log(1-p^{-k-1})\le2p^{-k-1}$ by the infinite geometric series. Summed over $p\le n^{1/3}$ this is $O(n^{-2/3})$ since $p^{k+1}>n$, and over the rest it is also $O(n^{-2/3})$ by summing $2j^{-3}$ over integers $j>n^{1/3}$ by integral comparison.
For $\sqrt n<p\le n$, increments with $j\ge3$ are unprofitable for large $n$ since the log term is at most $p^{-j}$. The same holds at $j=2$ if $p>2\sqrt n$. On $(\sqrt n,2\sqrt n]$,
$$nH(p,2)=n/p^2-1/2+O(1/\log n)$$
by the logarithm bounds above. Summing positive parts outside $S$ gives the claimed upper estimate since taking positive parts does not increase errors and $n^{1/3}=o(B/\log n)$.

For the lower estimate, take $P$ to be the product of the $a$ primes in the displayed main sum, allowing the empty product. Put $h=|S|$, $Y=n(1-1/\log n)$ and
$$
 b=\left\lceil\frac{\log P+3\log n+h\log 2}{\log Y}\right\rceil
 =a/2+O_C(B/\log n)
$$
since $\log P=(a/2)\log n+O(a)$. There are more than $b+h$ primes in $(Y,n]$ for large $n$. Use any $b$ of them outside $S$ for $Q$. Now $X\ge n^3 2^h$, so the earlier inclusion-exclusion argument gives a multiplier $z$ with $d=1$, as $n^2>h+1$. The size loss in log is at most $2/n$, the $Q$ loss at most $b/Y$, and the gain from each $p\mid P$ at least $1/(p^2+p+1)=1/p^2+O(n^{-3/2})$. This proves the matching lower estimate.

Thus for fixed $\lambda\ge0$ the worst protection of at most $\lfloor\lambda B\rfloor$ primes gives
$$
 \min_S M(n,S)=1+\frac{B}{n}\left(
 2\int_{\min(1+\lambda/2,\sqrt2)}^{\sqrt2}
 (t^{-2}-1/2)\,dt+o(1)\right).
$$
Indeed the largest weights are the earliest primes in the sum. Each fixed interval $(u\sqrt n,v\sqrt n]$ with $1\le u<v\le\sqrt2$ has $(2(v-u)+o(1))B$ primes by the cited estimate. Thus deleting the initial segment through the indicated lower limit differs from optimal deletion by $o(B)$ terms (or deletes everything when the budget exceeds the total asymptotically). Partitioning the remaining interval and bounding by endpoint weights gives the integral by Riemann sums. For a bounded number protected the coefficient is $3-2\sqrt2$. This analysis too is unconditional.
