# Protected improvements to an initial LCM

Write \(L=L_n=\operatorname{lcm}(1,\ldots,n)\), and \(S\) for any finite set of primes (even 2 is allowed). Protection means equality of exponents with \(L\), including zero exponents. We use natural logarithms.

**Finite transfer theorem.** Suppose each \((y,by]\), for real \(y\ge T>1\), contains at least \(K\) primes, with \(b>1\). Let \(n\) be integral, \(x=\sqrt n\ge T\), \(|S|\le h\). Here \(K,h\) are integers. Take positive integers \(u,v,k,r\) and reals
\[
 b^u\le A<x,\quad b^v\le B<x,\quad AB\le x,\quad k+h\le uK,\quad r+h\le vK.
\]
For \(0<d<n\), put
\[
 X_0=\frac{n^{r-k/2}}{B^r A^k},\quad
 M=\frac{d X_0}{n(h+1)}-2^h,\qquad
 F=(1-d/n)\left(1+\frac{k}{A^2 n+A x}\right)(1+B/n)^{-r}.
\]
Then at least \(M\) distinct protected integers \(0<m<L\) satisfy
\(\sigma(m)> F\sigma(L)\).

Indeed, chain \(u\) intervals starting at \(x\), and \(v\) starting at \(n/b^v>x\). After exclusions choose respectively \(k\) primes \(p\in(x,Ax]\) and \(r\) primes \(q\in(n/B,n]\) outside \(S\). These selections are disjoint by the band condition.
All occur to exponent one in \(L\), by the prime-power characterization \(v_p(L)=\max\{j:p^j\le n\}\). Put \(X=\prod q/\prod p\ge X_0\), \(D=L/X\), an integer. Use
\[
 m=Dt,\qquad (1-d/n)X\le t<X,\quad t\text{ integral and divisible by no prime in } S.
\]
In any half-open interval of length \(H\), inclusion-exclusion gives at least
\(H\prod_{s\in S}(1-1/s)-2^{|S|}\) such integers, since counting multiples of each subset product has error at most one. The product is at least \(1/(h+1)\) by bounding the \(i\)-th smallest prime below by \(i+1\) and telescoping. This proves the count and the construction ensures size and protection.

Write \(f(a)=\sigma(a)/a=\sum_{j\mid a}1/j\); it is multiplicative by unique factorization and increasing weakly under divisibility. Thus \(f(m)\ge f(D)\), even if \(t\) restores deleted factors. Consequently
\[
 \frac{\sigma(m)}{\sigma(L)}
 \ge\frac{t}{X}\frac{f(D)}{f(L)}
 =\frac{t}{X}\prod_p\left(1+\frac1{p^2+p}\right)
 \prod_q(1+1/q)^{-1}>F,
\]
by expansion and the strict lower bound on \(q\). This proves the theorem.

**Benchmark.** Use the granted occupancy result \(T=11562,b=1.01,K=9\). For every \(n\ge T^2\) take
\[
 h=8,\quad u=v=4,\quad A=B=1.05,\quad k=28,\quad r=16,\quad d=0.1.
\]
All conditions hold since \(1.01^4<1.05\). As \(1.05^{44}<10\) (e.g. \(1.05^{11}<1.73\)), \(M>n/900-256>n/1000\). Moreover
\(28/(A^2+A/x)>25\). By \((1+B/n)^{-16}\ge 1-16B/n\) (tangent bound by convexity),
\[
 F\ge (1-16.9/n)(1+25/n)>1+8/n
\]
since \(n>4225\). Thus even with eight arbitrary protections there are more than \(n/1000\) witnesses with \(c=8\).

## Sharp asymptotic stability

We now give a separate asymptotic consequence using only the unconditional prime number theorem \(\pi(z)\sim z/\log z\) for prime counts (for instance P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Theorem 5.1, first formula for \(z\ge4\cdot10^9\), DOI 10.1007/s11139-016-9839-4). No asymptotic estimate is needed for the benchmark.

Let \(N=x/\log n\), and let \(G_n(S)\) be the maximum of \(\log(\sigma(m)/\sigma(L))\) over protected positive \(m<L\), with value \(-\infty\) for an empty class. For any fixed \(C\ge0\), uniformly for \(|S|\le CN\) as \(n\to\infty\),
\[
 nG_n(S)=\sum_{\substack{x<p\le\sqrt2 x\\p\notin S}}
 \left(\frac n{p^2}-\frac12\right)+o(N). \tag{1}
\]
Here and below \(p\) runs over primes.

**Upper bound.** For each step to exponent \(j\ge1\) define
\[
 a(p,j)=\log\frac{f(p^j)}{f(p^{j-1})}
 =\log\left(1+\frac{1-1/p}{p^j-1}\right),
 \qquad \lambda=\frac{\log(1+1/n)}{\log n}.
\]
Then \((1-1/p)/p^j\le a(p,j)\le p^{-j}\), by
\(z/(1+z)\le\log(1+z)\le z\) for \(z\ge0\) (integrate \(1/(1+z)\)).
Consider the score \(\log f(m)-\lambda\log m\). Its increase from \(L\) bounds the requested log ratio above, since the omitted term is \((1+\lambda)\log(m/L)<0\). Each step included in \(L\) has nonnegative score increment \(a(p,j)-\lambda\log p\): for \(j=1\) use \(\log(1+1/p)\ge\log(1+1/n)\), and for \(j\ge2\) use \(a(p,j)\ge1/(2n)\) and \(\log p\le(\log n)/2\). Steps at new primes \(p>n\) have negative score already at \(j=1\), and increments decrease with \(j\).

Thus we need only count positive extra increments at unprotected primes. At \(p\le x\) all extra steps have \(j\ge3\). Their total \(a\) per prime is at most \(2/n\) by the geometric series starting at the first \(p^j>n\), and at most \(2/p^3\). Splitting at \(n^{1/3}\), bounding by a sum over integers and integrating the decreasing tail gives \(O(n^{-2/3})=o(N/n)\) overall. For \(x<p\le n\), steps with \(j\ge3\) similarly total \(O(1/n)\). The second step can be positive in score only for \(p\le 2x\) for large \(n\), since \(n\lambda\log p\ge(n/2)\log(1+1/n)\to1/2\) as a lower bound. Uniformly on \(x<p\le 2x\),
\[
 n(a(p,2)-\lambda\log p)=n/p^2-1/2+o(1)
\]
by the bounds above. Taking positive parts preserves this error, and there are \(O(N)\) primes here by the prime number theorem. This proves the upper bound.

**Lower bound.** Select all \(k\) primes in the sum (1), so \(k=O(N)\), and set
\(r=\lceil k/2+N/\sqrt{\log n}\rceil\).
Take the largest \(r\) unprotected primes at most \(n\). These \(q\) satisfy \(q/n=1+o(1)\) uniformly: for every fixed \(0<\epsilon<1\), the interval \(((1-\epsilon)n,n]\) has \(\sim\epsilon n/\log n\) primes, more than \(r+CN\) eventually. In particular the bands are disjoint and all selected exponents are one. Use the same construction of \(X,D,t\) as before with \(d=1\) (empty products allowed). Indeed
\[
 \log X\ge(r-k/2)\log n-O(N)\ge N\sqrt{\log n}-O(N),
\]
so \(X/(n(|S|+1))-2^{|S|}\) tends uniformly to infinity. Thus even the rounding step always succeeds for large \(n\). For any resulting witness,
\[
 n\log\frac{\sigma(m)}{\sigma(L)}
 \ge n\log(1-1/n)+\sum_p n a(p,2)-\sum_q n a(q,1)
 =\sum_p n/p^2-r+o(N),
\]
where sums are over the selections, since \(na(q,1)=1+o(1)\). Now \(r=k/2+o(N)\), proving (1).

**Worst protections and blocking.** For any fixed \(\alpha\ge0\), put \(b_*=\min(1+\alpha/2,\sqrt2)\). Then
\[
 \lim_{n\to\infty} x\log n\min_{|S|\le\alpha N} G_n(S)
 =2\int_{b_*}^{\sqrt2}(t^{-2}-1/2)\,dt .
\]
Indeed the main sum is minimized by protecting the smallest primes in its range first. For fixed \(1\le a<b\le\sqrt2\), prime counts on \((ax,bx]\) divided by \(N\) tend to \(2(b-a)\) by the prime number theorem. Hence removing through \(b_*x\) differs from the optimal removal by \(o(N)\) terms, each bounded; and approximating the continuous weight by step functions uniformly gives the integral. The error in (1) is uniform, and \(n/N=x\log n\). In particular the constant without protection is \(3-2\sqrt2\).

Allowing all primes for protection, the minimum number sufficient to prevent **any** strict improvement is
\[
 (2(\sqrt2-1)+o(1))N.
\]
The positive integral below this threshold gives necessity. For sufficiency protect every prime with a positive extra score increment. The score bound then rules out improvement. For \(p\le x\) such positivity requires \(p^3<1/(\lambda\log 2)=O(n\log n)\), costing only \(o(N)\) primes. Above \(x\), by decreasing increments and the uniform second-step estimate, all such primes lie below \((\sqrt2+\epsilon)x\) eventually for each fixed \(\epsilon>0\). The same prime count limit (also valid with any fixed upper endpoint larger than \(\sqrt2\)) followed by \(\epsilon\downarrow0\) gives the claimed upper bound.
