# Improving an LCM with frozen prime exponents

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(x=\sqrt n\), \(F(m)=\sigma(m)/m\), and use natural logarithms. Call a positive integer admissible if it is less than \(L\) and agrees with \(L\) in valuation at each prime of the finite set \(S\), of size \(s\). We allow 2 in \(S\).

## Transfer theorem

Suppose \((y,by]\) contains at least \(K\) primes for every real \(y\ge T\), where \(b>1\). Choose positive integers \(i,j,u,v\); put \(B=b^i,C=b^j\). Require
\[
 x\ge T,\quad n/C\ge T,\quad BC<x,\qquad
 u+s\le iK,\quad v+s\le jK.
\]
For any \(0<d<1\), at least
\[
 \frac{d\, n^{v-u/2}}{(s+1)B^u C^v}-2^s
\]
distinct admissible \(m\) lie in \([(1-d)L,L)\) and satisfy
\[
 \frac{\sigma(m)}{\sigma(L)}>
 (1-d)\frac{(1+1/(B^2 n+Bx))^u}{(1+C/n)^v}.
\]

Indeed, juxtapose the given intervals, starting at \(x\) and at \(n/C\), respectively. Choose \(u\) primes outside \(S\) in \((x,Bx]\) with product \(P\), and \(v\) outside \(S\) in \((n/C,n]\) with product \(Q\). The groups are disjoint; each prime occurs exactly once in \(L\), since its square exceeds \(n\). Set \(D=Q/P\). For each integer \(a\in[(1-d)D,D)\) avoiding all primes of \(S\) as factors, take
\[
 m=(L/Q)Pa .
\]
These integers are distinct and admissible. By inclusion-exclusion their number is at least
\(dD\prod_{p\in S}(1-1/p)-2^s\):
each squarefree product of a subset has a count of multiples differing by at most one from interval length divided by that product. The product of densities is at least \(1/(s+1)\) by bounding the \(k\)-th prime from below by \(k+1\). Use \(D\ge n^{v-u/2}/(B^u C^v)\).

By unique factorization \(F\) is the product of \(1+1/p+\cdots+1/p^e\) over exact prime powers \(p^e\), hence increasing under divisibility. Before multiplying by \(a\) we gain a factor \(1+1/(p^2+p)\) for each prime of \(P\) and lose a factor \(1+1/q\) for each prime of \(Q\). Multiplication by \(a\) cannot hurt this bound, even if it restores removed factors. Using \(m/L\ge1-d\) gives the claim, strictly by \(q>n/C\). The same proof only needs the two local prime supplies, with arbitrary \(B,C>1\).

## Explicit result

Use the granted occupancy with \(T=11562,b=1.01,K=9\). For **every** \(n\ge11562^2\) and \(s\le6\), more than \(n/80\) admissible integers in \([(1-1/n)L,L)\) satisfy
\[
 \sigma(m)>(1+8/n)\sigma(L).
\]
Indeed use \(i=j=4,u=30,v=17,d=1/n\). Then \(B=C<1.05,\ B^{47}<11\), so the count is at least \(n/77-64>n/80\). The size conditions hold immediately. Since \(B^2+B/x<10/9\), the ratio exceeds
\[
 (1-1/n)(1+27/n)(1-17\cdot1.05/n)>1+8/n
\]
by Bernoulli's inequality and expansion (the first-order coefficient is 8.15 and the second-order coefficient exceeds \(-500\)).

## Further consequence: sharp stability profile

Put \(H=x/\log x\) and \(w(t)=t^{-2}-1/2\). For any fixed \(A>0\), uniformly for \(s\le AH\), the maximum \(M(S)\) of \(\sigma(m)/\sigma(L)\) over admissible integers exists for sufficiently large \(n\) and satisfies
\[
 \frac nH\log M(S)
 =\frac1H\sum_{\substack{x<p\le\sqrt2 x\\p\notin S}} w(p/x)+o(1). \tag{1}
\]
All sums indexed by \(p\) are over primes. Thus for a budget of \(\lfloor\alpha H\rfloor\) protected primes, fixed \(\alpha\ge0\), the **minimum** over choices within budget of \(n(M(S)-1)/H\) tends to
\[
 \int_{\min(1+\alpha,\sqrt2)}^{\sqrt2} w(t)\,dt .
\]
This holds with or without the oddness restriction. In particular the unprotected constant is \(3/2-\sqrt2\).

We use only \(\pi(z)\sim z/\log z\), for instance by P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Corollary 5.2, (5.3): the lower and upper multipliers of \(z/\log z\) are \(1+1/\log z\) and \(1+1.2762/\log z\) for \(z\ge599\). Thus counts in \((ax,bx]\) divided by \(H\) tend to \(b-a\) for fixed \(0<a<b\).

**Lower bound.** Use as \(P\) the product of all \(u\) primes in (1); \(u\le H\) eventually. Fix \(0<\epsilon<1/2\), take
\[
 v=\lceil u/2+ (A+5)H/\log n\rceil ,
\]
and take \(Q\) from \(v\) unprotected primes in \(((1-\epsilon)n,n]\), possible since this interval contains asymptotically \(\epsilon n/\log n\) primes. Eventually \(v\le H\), and
\[
 \log D\ge(v-u/2)\log n-v\log 2-u\log\sqrt2
 >(A+3)H .
\]
With \(d=1/n\) the inclusion-exclusion count above is positive, since \(D/(n(s+1))>2^s\) eventually. This includes \(u=0\), with empty product 1. Keeping individual gain factors in the transfer proof gives
\[
 n\log M(S)\ge -O(1)+\sum_{p\mid P} (p/x)^{-2}
 -O(u/x)-v/(1-\epsilon).
\]
Indeed \(n\log(1+1/(p^2+p))=(p/x)^{-2}+O(1/x)\) uniformly here, by \(z-z^2/2\le\log(1+z)\le z\) for \(z\ge0\). Since \(v=u/2+o(H)\), after division by \(H\) the shortfall from the right-hand sum in (1) divided by \(H\) is at most \(\epsilon/(1-\epsilon)+o(1)\). Now let \(\epsilon\) decrease to zero.

**Upper bound.** Put \(\lambda=\log(1+1/n)/\log n\). For \(m<L\),
\[
 \log(\sigma(m)/\sigma(L))<
 \log(F(m)/F(L))-\lambda\log(m/L).
\]
The right side adds over prime exponent changes. A step from \(k-1\) to \(k\) contributes
\[
 g_p(k)=\log(1+1/(p+\cdots+p^k))-\lambda\log p,
\]
decreasing in \(k\); a reverse step contributes its negative. All steps present in \(L\) have nonnegative contribution in the forward direction: for \(x<p\le n\) this follows from \(k=1\), and for \(p\le x,\ p^k\le n\), the logarithm is at least \(1/(1+p+\cdots+p^k)\ge1/(2n)\), whereas \(\lambda\log p\le1/(2n)\). Thus no removals help this upper bound. Nor do additions at \(p>n\).

At \(p\le x\), all possible extra steps together contribute at most \(2/n\) per prime, by summing \(p^{-k}\) for \(p^k>n\). For \(n^{2/5}<p\le x\) even \(2n^{-6/5}\) suffices, since \(k\ge3\). Thus their total is \(o(H/n)\) by counting integers. At \(x<p\le n\), steps beyond the second contribute at most \(2/p^3\) per prime, totaling \(O(1/n)\) by integral comparison. The second step cannot help at \(p\ge2x\), since \(1/p^2\le1/(4n)<\lambda\log x\) for large \(n\). For \(x<p<2x\),
\[
 n g_p(2)=w(p/x)+O(1/\log n)
\]
uniformly by the same logarithm estimates. Summing only positive parts for unprotected primes gives the upper bound in (1), since there are \(O(H)\) primes in this range.

Finally, the uniform bound implies that replacing \(\log M\) by \(M-1\) costs \(o(H/n)\). The sum is minimized by protecting the smallest primes in the indicated interval first, since \(w\) decreases. With \(b=\min(1+\alpha,\sqrt2)\) this removes, up to \(o(H)\) terms, precisely those up to \(bx\), by the interval count above. The remaining normalized sum converges to the stated integral by upper and lower sums on fixed partitions. Minima exist since only primes up to \(L\) matter.

If 2 may be protected, the least number of protections preventing **any** strict improvement is asymptotic to \((\sqrt2-1)H\). The positive integral gives necessity below that threshold. For sufficiency fix \(0<\eta<2-\sqrt2\), protect all primes up to \(n^{2/5}\) and all in \((x,(\sqrt2+\eta)x]\). This costs \((\sqrt2-1+\eta+o(1))H\). All remaining extra steps are nonpositive: for \(n^{2/5}<p\le x\) use \(p^{-3}< n^{-6/5}<\lambda\log p\) eventually; above \((\sqrt2+\eta)x\) up to \(2x\) use the uniform negative bound on \(w\), and beyond use the previous estimates. Thus every admissible ratio is strictly below one. Letting \(\eta\) tend to zero proves the assertion.
