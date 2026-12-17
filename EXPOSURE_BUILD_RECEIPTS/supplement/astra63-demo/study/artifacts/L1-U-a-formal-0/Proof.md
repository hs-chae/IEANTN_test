# Protected perturbations of an LCM

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(\sigma(d)=\sum_{e\mid d}e\), and use natural logarithms. A protected prime is one at which we require the exponent in the candidate integer to equal that in \(L\).

**Conclusion.** For every integer \(n\ge9968^2\), even with any **14** primes protected (including possibly 2), there are at least \(n^3\) distinct integers
\[
 (1-n^{-2})L<m<L,\qquad \sigma(m)>(1+8/n)\sigma(L)
\]
respecting the protection. The sole prime-distribution input for this conclusion is the granted unconditional statement that every \((y,1.01y]\), real \(y\ge9968\), contains at least seven distinct primes.

## A transfer theorem

Suppose \(r>1,T\ge1\) and every \((y,ry]\) for real \(y\ge T\) contains at least \(K\ge1\) primes. Let \(a,b\) be positive integers and let \(h\ge0\) be an integer bound for the number of protected primes. Put
\[
 u=\lceil(a+h)/K\rceil,\quad v=\lceil(b+h)/K\rceil,
 \quad X=r^u\sqrt n,\quad Y=n/r^v.
\]
For integer \(n\ge2\) require \(\sqrt n\ge T,\ X\le Y\). Choose \(0<\delta\le1/2\) and set
\[
 D=Y^b/X^a,\qquad
 G=\frac{a}{X^2+X+1}-\frac bY-2\delta.
\]
There are at least
\[
 \max\{0,\lceil\delta D/(h+1)-2^h\rceil\}
\]
distinct integers in \(((1-\delta)L,L)\) respecting the protection and satisfying \(\sigma(m)>e^G\sigma(L)\). Thus any \(c\le nG\) works for the linear comparison when the count is positive.

Indeed the consecutive ratio-\(r\) intervals partitioning \((\sqrt n,X]\) and \((Y,n]\) give, after exclusions, sets of respectively \(a,b\) available primes (select exactly these counts). Call the sets \(P,Q\) and their products \(A,B\). All these primes occur exactly once in \(L\) since the exponent is the greatest integer \(k\ge0\) with \(p^k\le n\). Put \(R=B/A\ge D\), and take
\[
 m=(L/B)At,\qquad (1-\delta)R<t<R
\]
for integers \(t\) avoiding divisibility by every protected prime. These give distinct integers in the required interval with the required valuations. In any open positive interval of length \(w\), the number of multiples of \(d\ge1\) differs from \(w/d\) by at most one, by rounding the endpoints. Inclusion-exclusion therefore gives at least
\[
 w\prod_{s\text{ protected}}(1-1/s)-2^h\ge w/(h+1)-2^h
\]
admissible integers, since the \(i\)-th smallest protected prime is at least \(i+1\). Apply this with \(w=\delta R\).

The function \(F(d)=\sigma(d)/d\) is the product over prime powers exactly dividing \(d\) of \(1+p^{-1}+\cdots+p^{-k}\), by enumerating divisors. Thus it cannot decrease under multiplication by any integer, even if \(t\) shares factors with \(AB\). Consequently
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 > \log(1-\delta)+
 \sum_{p\in P}\log(1+1/(p^2+p))
 -\sum_{q\in Q}\log(1+1/q)\ge G.
\]
Here \(x/(1+x)\le\log(1+x)\le x\) for \(x\ge0\), and \(\log(1-\delta)\ge-2\delta\), by integration. This proof also applies directly to given sets in the indicated ranges without any occupancy hypothesis.

**Specialization.** Take \(r=101/100,T=9968,K=7,h=14,a=56,b=35,\delta=n^{-2}\). Then \(u=10,v=7\). By integer powering \(r^{20}<1.221, r^7<1.073\), so \(X<Y\) and \((X^2+X+1)/n<1.222\). Hence
\[
 nG>56/1.222-35(1.073)-2/n>8.
\]
Moreover \(D=n^7/r^{805}>n^6\), since \(r^{805}<e^9<3^9<n\). Thus \(\delta D/15-2^{14}>n^3\), proving the conclusion.

## Further consequence: sharp asymptotic stability profile

Let \(M=\sqrt n/\log n\), and let \(S\) now vary with \(n\), with \(|S|=o(\sqrt n)\). For a real \(z\), write \(z_+=\max(z,0)\). Let \(E(n,S)\) be the maximum of \(\sigma(m)/\sigma(L)-1\) over protected \(0<m<L\). Then
\[
 \frac nM E(n,S)=\frac1M
 \sum_{\sqrt n<p\le\sqrt{2n},\ p\notin S}
 \left(\frac n{p^2}-\frac12\right)+o(1).                 \tag{1}
\]
The maximum exists for all sufficiently large \(n\), and the same formula holds restricting to \(m>(1-n^{-2})L\). Errors are uniform for \(|S|\le H(n)\) for any fixed \(H(n)=o(\sqrt n)\).

We use the unconditional prime number theorem \(\pi(x)\sim x/\log x\), for instance P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. **45** (2018), 227–251, doi:10.1007/s11139-016-9839-4, Theorem 5.1 (its expansion for \(x\ge4\cdot10^9\) suffices). In particular the number of primes in \((c\sqrt n,d\sqrt n]\) is \((2(d-c)+o(1))M\) for fixed \(0<c<d\).

For an upper bound charge each exponent step at \(p\) a price \(\lambda\log p\), with \(\lambda=1/((n+1)\log n)\). Indeed
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 = (1+\lambda)\log(m/L)+
 [\log F(m)-\lambda\log m]-[\log F(L)-\lambda\log L].
\]
The first term is negative. In the bracketed functional the step from exponent \(k-1\) to \(k\) is worth
\[
 d_{p,k}-\lambda\log p,\qquad
 d_{p,k}=\log(1+1/(p+\cdots+p^k)).
\]
All steps present in \(L\) have nonnegative worth: for \(k=1\) use \(d_{p,1}\ge1/(p+1)\); for \(k\ge2\) use
\(d_{p,k}\ge1/(1+p+\cdots+p^k)\ge1/(2n)\) and \(p\le\sqrt n\). Deletions therefore cannot help this upper bound. For \(p>n\), \(d_{p,k}\le p^{-k}\le1/(n+1)\) so additions have nonpositive worth.

Sum only positive worths of possible additions at unprotected primes. For \(p\le n^{1/3}\) the tail of \(p^{-k}\) starting at the first missing exponent is at most \(2/n\) per prime. For \(n^{1/3}<p\le\sqrt n\) it is at most \(2/p^3\) per prime. Together these contribute \(O(n^{-2/3})\) by integral comparison over integers. Similarly steps \(k\ge3\) above \(\sqrt n\) contribute \(O(1/n)\). For \(\sqrt n<p\le n\) the remaining second step has worth at most
\[
 1/p^2-1/(2(n+1))\le (1/p^2-1/(2n))_++1/(2n^2).
\]
Summing gives the desired upper estimate for the logarithmic gain, with error \(o(M/n)\). The estimate is \(O(M/n)\), so exponentiating gives the same upper estimate for the relative excess.

For the converse, take all unprotected primes in \((\sqrt n,\sqrt{2n}]\) as \(P\), of size \(a=O(M)\), possibly zero (empty product one). Fix \(0<\epsilon<1/4\) and take \(b=\lceil a/2+\epsilon M\rceil\) unprotected primes in \(((1-\epsilon)n,n]\) as \(Q\). This is possible for large \(n\) since the interval contains \(\sim\epsilon n/\log n\) primes. With the previous product notation,
\[
 \log R\ge b\log((1-\epsilon)n)-(a/2)\log(2n)
 \ge\epsilon\sqrt n-O(M).
\]
Hence \(n^{-2}R/(|S|+1)>2^{|S|}\) eventually, so the same rounding argument supplies \(m\) with \(\delta=n^{-2}\). Its logarithmic gain multiplied by \(n\) exceeds
\[
 \sum_{p\in P}\frac n{p^2+p+1}-\frac b{1-\epsilon}-\frac2n
 \ge \sum_{p\in P}(n/p^2-1/2)-O(\epsilon M)-O(1),
\]
since replacing the denominators costs \(O(1/\sqrt n)\) per prime. The constants here are independent of \(\epsilon\). Relative excess dominates logarithmic gain; divide by \(M\) and let \(\epsilon\) tend to zero after taking limits in \(n\). This proves (1).

In particular, for fixed \(\rho\ge0\), the minimum of \((n/M)E(n,S)\) over \(|S|\le\lfloor\rho M\rfloor\) tends to
\[
 2\int_{z}^{\sqrt2}(t^{-2}-1/2)\,dt
 =2/z+z-2\sqrt2,\qquad z=\min(1+\rho/2,\sqrt2).
\]
Indeed the sum is minimized by protecting the smallest primes in its window first, up to exhaustion. By the fixed-interval prime counts, this removes the portion up to \(z\sqrt n\) with at most \(o(M)\) primes discrepancy. On the remainder the same counts applied to fixed partitions give the integral by upper and lower Riemann sums. This extremal choice uses only odd primes for large \(n\). In particular for any bounded protection budget the sharp leading constant is \(3-2\sqrt2\) on scale \(1/(\sqrt n\log n)\).
