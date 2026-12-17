# Trading prime powers under valuation constraints

Write $L=L_n=\mathrm{lcm}(1,\ldots,n)$, $v_p$ for the exponent of a prime and $\sigma$ for the sum of positive divisors. All results below are unconditional.

**Transfer theorem.** Let $n>1$ be integral, $a>1$, $0<b<1$ and $a\sqrt n\le bn$. Suppose the prime counts in
$$
(\sqrt n,a\sqrt n],\qquad (bn,n]
$$
are at least $r+s,d+s$ respectively, for nonnegative integers $r,d,s$. Set
$$
H=a^2+a/\sqrt n+1/n,\qquad
B=b^d a^{-r} n^{d-r/2}.
$$
For $0<e\le n/2$ and any set $S$ of at most $s$ primes, there are at least
$$
\frac{e B}{n(s+1)}-2^s
$$
distinct integers $0<m<L$ matching all valuations of $L$ on $S$ and satisfying
$$
\frac{\sigma(m)}{\sigma(L)}>1+\frac{r/H-d/b-2e}{n}.
$$
In particular, given occupancy $K$ on every $(y,hy]$ for real $y\ge T$ ($h>1$), take $n\ge T^2$, $a=h^i$, $b=h^{-j}$ with positive integers $i,j$ and the same separation condition. The counts suffice whenever $r+s\le iK$, $d+s\le jK$, by disjoint geometric subdivision. Widening either interval while preserving separation also works.

**Proof.** Choose $r,d$ unprotected primes from the respective intervals with products $Q,D$. Each occurs exactly once in $L$ since its square exceeds $n$. Put $X=D/Q\ge B$. For every integer $t$ in
$$[(1-e/n)X,X)$$
coprime to all primes of $S$, use $m=(L/D)Qt$. These are distinct, positive and strictly below $L$, and have the required valuations, including at protected primes above $n$. Inclusion-exclusion counts the eligible integers with error at most $2^s$ from the length times $\prod_{p\in S}(1-1/p)$, since the count of multiples of any given modulus differs from length divided by modulus by at most one. The product is at least $1/(s+1)$ by bounding the $k$th smallest prime from below by $k+1$.

By unique factorization $F(u)=\sigma(u)/u$ is the product of local sums $1+1/p+\cdots+p^{-v_p(u)}$, hence nondecreasing under divisibility. Thus the logarithmic gain in $F$ is at least the gain before multiplying by $t$. Each first-interval prime $q$ chosen contributes
$$
\log(1+1/(q^2+q))\ge 1/(q^2+q+1)\ge 1/(nH),
$$
each second-interval prime $p$ chosen costs $\log(1+1/p)\le 1/(bn)$. Also $\log(m/L)\ge\log(1-e/n)\ge-2e/n$, strictly for the latter bound since $e>0$. These log inequalities follow by integrating $1/u$. Adding and using $\exp z\ge1+z$ proves the theorem.

**Benchmark.** Use the granted occupancy $K=7,h=1.01,T=9968$. For every integer $n\ge9968^2$ and every set of at most four primes (even 2 allowed), there are at least $n$ solutions with **$c=15$**. Indeed take
$$
(i,j,r,d,s,e)=(10,6,66,36,4,1/4),\qquad a=1.105,\quad b=0.94.
$$
Here $1.01^{10}<a$, $1.01^6 b<1$, $a<b\cdot9968$, and $70=66+4$, $42\ge36+4$. Direct rational comparisons give
$$
H<1.222,\quad 66/1.222-36/0.94-1/2>15,\qquad
10000\cdot0.94^{36}>1.105^{66}.
$$
Thus $B>n^3/10000$ and the multiplicity exceeds $n^2/200000-16>n$.

**Larger budgets.** Still at the same threshold, one can protect up to 24 arbitrary primes with $c=9$ and at least $n$ witnesses. Take
$$
(i,j,r,d,s,e)=(14,10,74,41,24,1/4),\qquad a=1.15,\quad b=0.90.
$$
Indeed $1.01^{14}<a<b\cdot9968$, $1.01^{10}b<1$, $98=74+24$ and $70\ge41+24$. Here
$$
H<1.323,\quad 74/1.323-41/0.90-1/2>9,\qquad
4000000\cdot0.90^{41}>1.15^{74}.
$$
Thus $B>n^4/4000000$ and the count exceeds $n^3/400000000-2^{24}>n$.

## A sharp asymptotic protection profile

How much advantage remains when the number of protected primes grows? Put $x=\sqrt n$, $U=x/\log x$, and let $s=s(n)$ be nonnegative integers with $s/U\to\alpha\ge0$ finite. Take the worst case over $S$ of size at most $s$, either allowing 2 or requiring odd primes only. Then
$$
\min_S\max_{1\le m\le L,\ v_S(m)=v_S(L)}
\log\frac{\sigma(m)}{\sigma(L)}
=\frac{U}{n}\left(\int_{\min(1+\alpha,\sqrt2)}^{\sqrt2}
(u^{-2}-1/2)\,du+o(1)\right),
$$
where $v_S$ denotes the list of protected exponents. The option $m=L$ simply floors the optimum at zero. Only finitely many primes up to $L$ matter. For $\alpha<\sqrt2-1$ this implies a strict improvement beating every fixed $c/n$ in relative gain eventually. For $\alpha>\sqrt2-1$, if 2 may be protected there is eventually a choice forcing **no** strict improvement. With odd protection alone one can at least force relative gain at most $1/n$ then.

We use $\pi(z)\sim z/\log z$, for example by P. Dusart, “Explicit estimates of some functions over primes”, Ramanujan J. 45 (2018), 227–251, Corollary 5.2 (5.3), both bounds valid for $z\ge599$. Thus counts on $(Ax,Bx]$ divided by $U$ tend to $B-A$ for fixed $0<A<B$, and sums of continuous weights of $p/x$ there divided by $U$ tend to their integrals by upper and lower step approximations.

**Upper bound.** Use the auxiliary objective
$$
\log F(m)-\lambda\log m,\qquad \lambda=\log(1+1/n)/\log n .
$$
Its increase dominates the desired log ratio for $m\le L$. Its increment on raising exponent $k-1$ to $k$ at $p$ is
$$
w(p,k)=\log(1+1/(p+\cdots+p^k))-\lambda\log p,
$$
decreasing in $k$. No removal from $L$ helps: for $k=1,p\le n$ this is immediate, and for $k\ge2,p^k\le n$ the log term is at least
$1/(1+p+\cdots+p^k)>(1-1/p)/n\ge1/(2n)$
while the penalty is at most $1/(2n)$. No new prime above $n$ helps either.

At primes $p\le x$, all further increments together, ignoring penalties, give at most $2/p^{v_p(L)+1}<2/n$ per prime by geometric summation (bounding each logarithm by $p^{-k}$). For $p\le n^{1/3}$ this totals $O(n^{-2/3})$; for $n^{1/3}<p\le x$ use instead $2/p^3$, summing over integers to obtain the same order. Above $x$, cubes and higher likewise give $O(1/n)$. These errors are $o(U/n)$.

Only squares with $x<p\le n$ remain. Positive $w(p,2)$ requires $p^2<2(n+1)$, by the bounds $1/p^2$ on the log term and $1/(2(n+1))$ from below on the penalty. Uniformly for $x<p\le 2x$,
$$
n w(p,2)=(p/x)^{-2}-1/2+o(1)
$$
by the log inequalities. Protect the first $s$ primes above $x$. On $(x,2x]$ this removes the initial segment up to $(1+\alpha)x$ (clipped at $2x$), up to $o(U)$ discrepancies by the count asymptotic. Summing the positive parts gives the claimed upper bound.

If $\alpha>\sqrt2-1$, protect instead all primes through $n^{2/5}$ and all in $(x,\sqrt{2(n+1)}]$, omitting 2 if required. This fits eventually by the count asymptotic (squeeze the moving endpoint). For $n^{2/5}<p\le x$ further increments have log term at most $n^{-6/5}$ and penalty at least $2/(5(n+1))$. Thus no unprotected positive increments remain except possibly at 2. Even there the factor in $F$ from arbitrary increases is at most
$$
(1-2^{-v_2(L)-1})^{-1}\le 1+1/n
$$
since $2^{v_2(L)+1}\ge n+1$. This proves the extra assertions.

**Lower bound.** Only $\alpha<\sqrt2-1$ needs proof. Take all unprotected primes $q$ in $(x,\sqrt2 x]$, numbering $r=O(U)$. Fix $0<\delta<1/2$, and take
$d=\lceil r/2+\delta U\rceil$ unprotected primes from $((1-\delta)n,n]$, possible for large $n$ since the count is asymptotic to $\delta n/\log n$. Apply the construction above with $e=1$. Indeed
$$
\log B\ge\delta U\log n-O_\delta(U)
$$
so the multiplicity bound tends to infinity even after subtracting $2^s$. Retain the individual gains rather than their minimum. The log ratio times $n/U$ is at least
$$
\frac1U\sum_q ((q/x)^{-2}-1/2)
-\frac{r}{2U}\frac{\delta}{1-\delta}
-\frac{\delta}{1-\delta}-o(1),
$$
by $n/(q^2+q+1)=(q/x)^{-2}+O(1/x)$ and the removal and rounding bounds. The sum of nonnegative decreasing weights is smallest when the first $s$ primes in the interval are protected. As above that normalized sum tends to the stated integral. Taking the lower limit and then sending $\delta$ to zero finishes the proof.
