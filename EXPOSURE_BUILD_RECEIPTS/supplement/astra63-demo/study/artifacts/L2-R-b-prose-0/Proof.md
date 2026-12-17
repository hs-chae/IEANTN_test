# Stable improvement over the initial LCM

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(x=\sqrt n\), and call a positive integer below \(L\) admissible if it preserves all valuations of \(L\) on the finite prime set \(S\). All results below are unconditional; even 2 may belong to \(S\).

**Benchmark.** For every integer \(n\ge11562^2\) and \(|S|\le6\) there are at least \(n^2\) distinct admissible \(m\) with
\[
\sigma(m)>(1+30/n)\sigma(L).
\]

## A transfer theorem

Take \(n\ge2,\ |S|\le r\), with \(r\) a nonnegative integer. Choose disjoint sets of primes outside \(S\), all in \((x,n]\), with products \(P,D\), respectively. Put \(X=D/P\). For \(0<h<1\) there are at least
\[
hX2^{-r}-2^r
\]
distinct admissible integers satisfying
\[
\log\frac{\sigma(m)}{\sigma(L)}
>\log(1-h)+(1-1/x)\sum_{p\mid P}p^{-2}-\sum_{q\mid D}q^{-1}. \tag{1}
\]
Indeed, use
\[
 m=(L/D)P a,\qquad (1-h)X\le a<X,\quad a\in\mathbb Z,\quad s\nmid a\ (s\in S).
\]
Each divisor of the product of the protected primes has a multiple count in this half-open interval differing from its length divided by that divisor by less than one. Inclusion-exclusion gives the stated bound since \(\prod_{s\in S}(1-1/s)\ge2^{-r}\). These integers give distinct \(m\), integral since \(D\mid L\), with the required size and valuations.

By unique factorization, \(F(b)=\sigma(b)/b\) is the product of \(1+1/p+\cdots+p^{-v_p(b)}\) over primes and thus is nondecreasing under divisibility. Every prime in the two sets has exponent one in \(L\). Before multiplying by \(a\), doubling the exponent at \(p\mid P\) gains in \(\log F\)
\[
\log(1+1/(p^2+p))>1/(p^2+p+1)>(1-1/x)/p^2,
\]
and removing \(q\mid D\) costs \(\log(1+1/q)<1/q\). Here and below \(u/(1+u)<\log(1+u)<u\) for \(u>0\), by integration. Multiplication by \(a\) cannot lower \(F\), even with common factors. Now \(m/L=a/X\ge1-h\), proving (1) for nonempty trades (for both sets empty the count bound is negative and we assert nothing).

**Occupancy parameters.** Suppose every \((y,by]\), \(y\ge T\), has at least \(K\) primes, with \(b>1\). For positive integers \(u,v\) let
\[
 A=b^u,\quad B=b^v,\quad x\ge T,\quad AB\le x,\quad
 k=uK-r>0,\quad 1\le d\le vK-r.
\]
Here \(K,d\) are integers. With \(h=1/(4n)\), there are at least
\[
 \frac{n^{d-k/2}}{4n\,2^r B^d A^k}-2^r \tag{2}
\]
admissible integers with \(\sigma(m)/\sigma(L)>1+c/n\), where
\[
 c=(1-1/x)\left(K\sum_{i=1}^u b^{-2i}-r\right)-dB-1/2. \tag{3}
\]
Indeed select \(K\) primes per successive interval with endpoints \(x b^{i-1},x b^i\), \(1\le i\le u\). Discard exactly \(r\) primes including all protected ones selected. For the remaining product \(P\), the sum of \(n/p^2\) is at least the parenthesis in (3), since each discard loses at most one. In the disjoint range \((n/B,n]\) there are \(v\) more such geometric intervals, so choose \(d\) unprotected primes there for \(D\). Thus \(X\ge n^{d-k/2}/(B^d A^k)\). Apply (1), using \(\log(1-h)>-h/(1-h)\ge-1/(2n)\) and \(e^z\ge1+z\).

For the benchmark use the granted occupancy theorem \((T,b,K)=(11562,101/100,9)\) and
\[
 (u,v,r,k,d)=(16,9,6,138,75).
\]
Here \(A<1.18, B<1.10\), and \(B^{75}A^{138}=b^{2883}<3^{29}<10^{14}<n^2\) since \(b^{100}<e<3\) (also immediate by the binomial expansion and \(j!\ge2^{j-1}\) for \(j\ge1\)). Thus (2) exceeds \(n^3/256-64>n^2\). By convexity \(b^{-2i}\ge1-2i/100\), so (3) is at least
\[
 .9999\,[9(16-.02\cdot136)-6]-75(1.10)-.5>30.
\]
This proves the benchmark.

In fact the same conclusion holds for **twelve** protected primes. Use \((u,v,r,k,d)=(16,10,12,132,72)\), so \(A^k B^d=b^{2832}<n^2\) and (2) exceeds \(n^3/16384-4096>n^2\). For clarity, the rational comparison for (3) is
\[
 (1-1/11562)\left(9\frac{1-b^{-32}}{b^2-1}-12\right)-72b^{10}-1/2>30
\]
by clearing denominators with \(b=101/100\).

## Sharp first-order stability law

For a further consequence let \(M=x/\log x\), \(w(t)=\max(0,t^{-2}-1/2)\) for \(t\ge1\), and let \(H(n,S)\) be the maximum of \(\log(\sigma(m)/\sigma(L))\) over admissible integers. For every fixed \(C>0\), uniformly over \(|S|\le CM\), for sufficiently large \(n\) the maximum exists and
\[
 nH(n,S)=\sum_{x<p\le\sqrt2 x,\ p\notin S} w(p/x)+O_C(M/\log n). \tag{4}
\]
Consequently if nonnegative integers \(r=r(n)\) satisfy \(r/M\to\rho<\infty\), then
\[
 \lim_{n\to\infty}\frac nM\min_{|S|\le r} H(n,S)
 =\begin{cases}
 1/(1+\rho)+(1+\rho)/2-\sqrt2,&\rho<\sqrt2-1,\\
 0,&\rho\ge\sqrt2-1 .
 \end{cases} \tag{5}
\]
The same limit holds restricting protection to odd primes. The zero case concerns only this scale, not the sign of smaller terms.

**Upper bound.** Put \(\epsilon=\log(1+1/n)/\log n\). Since \(\epsilon<1\) and \(m<L\), the gain in \(\log\sigma\) is at most the gain in \(\log F(b)-\epsilon\log b\) from \(L\) to \(m\). The latter has increments for the \(j\)-th copy of prime \(p\)
\[
 I(p,j)=\log\left(1+\frac{1-1/p}{p^j-1}\right)-\epsilon\log p .
\]
For \(p^j\le n\) these are nonnegative: for \(j=1\) use \(p\le n\), and for \(j\ge2\) the logarithm is at least \(\log(1+1/(2n))\ge\tfrac12\log(1+1/n)\), while \(p\le x\). Thus removals cannot help this objective. Among additions \(p^j>n\), first copies have negative increments. For \(j\ge3\) the total positive contribution, even ignoring protection, is \(O(n^{1/3}/n)\): for each \(p\le n^{1/3}\) sum at most \(2/p^j\) over the tail starting beyond \(n\), costing at most \(4/n\); for larger primes sum at most \(4/p^3\) each, then compare with the integral over all integers.

For \(j=2, p>x\), no positive increment occurs for \(p\ge2x\) since the logarithm is below \(1/p^2\) and the penalty at least \(1/(2(n+1))\). On \((x,2x]\),
\[
 n I(p,2)=(x/p)^2-1/2+O(1/\log n),
\]
by the logarithm bounds and \(\log p=\tfrac12\log n+O(1)\). Taking positive parts preserves the error. There are \(O(M)\) such primes by the prime number theorem; protected primes make no change. This gives the asserted upper estimate.

**Lower bound.** We use the unconditional bounds of P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Corollary 5.2 (5.3): for \(z\ge599\),
\[
 \frac z{\log z}(1+1/\log z)\le\pi(z)\le
 \frac z{\log z}(1+1.2762/\log z).
\]
These imply both the prime number theorem used here and \(\gg n/\log^2 n\) primes in \((n(1-4/\log n),n]\): subtract the upper bound at the left from the lower at the right, obtaining \((4+1-1.2762+o(1))n/\log^2 n\) by expanding the left endpoint logarithm.

Use for \(P\) all primes in (4), numbering \(k=O(M)\), and for \(D\) take
\[
 d=\left\lceil k/2+10(1+C)M/\log n\right\rceil
\]
unprotected primes from that short interval, possible since its count dominates \(M\). Then
\[
 \log X\ge(d-k/2)\log n-k\log\sqrt2+d\log(1-4/\log n).
\]
Since \(k\le M\) eventually by the prime number theorem, this exceeds \(2CM\log 2+\log(8n)\) eventually. Hence the count for (1) with \(r=|S|,h=1/(4n)\) is positive. The scaled removal cost is at most \(d/(1-4/\log n)=k/2+O_C(M/\log n)\); the remaining errors are \(O(1+k/x)\). This proves (4).

Finally the minimum of the main sum in (4) deletes the first \(r\) primes in the range, or all if fewer, because the weights decrease. For fixed \(1\le a<b\le\sqrt2\), the count in \((ax,bx]\) divided by \(M\) tends to \(b-a\) by the prime number theorem. Thus deleting instead up to \(x\min(1+\rho,\sqrt2)\) changes only \(o(M)\) terms. Bounding the continuous weights above and below on finite subdivisions and then refining gives the integral of \(w\) from \(\min(1+\rho,\sqrt2)\) to \(\sqrt2\), yielding (5). All deleted primes are odd for large \(n\), and primes beyond \(n\) impose no issue (only finitely many protection choices matter for the minimum since \(m<L\)).
