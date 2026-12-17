# Protected divisor-sum improvements below an LCM

Write \(L=\operatorname{lcm}(1,\ldots,n)\). Protection means equality with the prime exponents of \(L\), including zero exponents. All results below are unconditional.

**Finite result.** For every integer \(n\ge9968^2\) and any set of at most **five** primes (even 2 is allowed), there are more than \(n^7/700\) distinct protected integers \(0<m<L\) with
\[
\sigma(m)>(1+5/n)\sigma(L).
\]
In fact all can be taken above \((1-1/n)L\).

### Transfer theorem

Suppose every real \(y\ge T\) gives at least \(K\) primes in \((y,ry]\), with \(r>1\). Put \(x=\sqrt n\), where \(n>1\) is integral. Let \(i,j,a,b\) be positive integers, \(h\ge0\) integral, with
\[
 x\ge T,\qquad x>r^{i+j},\qquad a+h\le iK,\quad b+h\le jK.
\]
For any \(S\) of at most \(h\) primes and real \(0<d<n\), define
\[
 C=\frac{an}{r^{2i}n+r^i x+1}-br^j-\frac{dn}{n-d},
 \qquad B=\frac{d n^{b-a/2-1}}{(h+1)r^{ia+jb}}-2^h.
\]
For any real \(c\ge0\) with \(C\ge c\), more than \(B\) distinct protected integers in \(((1-d/n)L,L)\) satisfy \(\sigma(m)>(1+c/n)\sigma(L)\).

Indeed, adjacent occupancy intervals give disjoint pools
\((x,r^i x]\) and \((n/r^j,n]\), since \(n/r^j>r^ix\). After deleting protected primes choose respectively \(a,b\) primes, forming sets \(P,Q\) with products \(A,D\). Each occurs exactly once in \(L\), since its square exceeds \(n\). Write
\[
 R=D/A\ge n^{b-a/2}r^{-ia-jb},\quad M=LA/D.
\]
Use \(m=Mu\) for integers \((1-d/n)R<u<R\) avoiding all prime divisors in \(S\). These are distinct, positive and protected. In any open interval of length \(W\) the number of multiples of any positive integer \(k\) differs from \(W/k\) by at most one (by rounding endpoints). Inclusion-exclusion therefore gives at least
\(W\prod_{s\in S}(1-1/s)-2^{|S|}\)
survivors. To ensure strictness in the theorem, note that actually \(D>(n/r^j)^b\). The product is at least \(1/(h+1)\) by ordering the primes (the kth is at least \(k+1\)). This proves the count with \(W=dR/n\).

Write \(f(v)=\sigma(v)/v=\sum_{e\mid v}1/e\); it is nondecreasing under divisibility and factors over prime powers by unique factorization. Thus
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 >\log(1-d/n)+
 \sum_{p\in P}\log(1+1/(p^2+p))-
 \sum_{q\in Q}\log(1+1/q).
 \tag{1}
\]
Here no coprimality between \(u\) and \(M\) is needed. By \(z/(1+z)\le\log(1+z)\le z\) for \(z>-1\) (integrate the reciprocal), the right side is at least \(C/n\). Exponentiation proves the claim.

Use the supplied unconditional occupancy theorem \((T,K,r)=(9968,7,101/100)\) with
\((i,j,a,b,h,d)=(7,5,44,30,5,1)\).
Indeed \(r^{14}<1.15, r^5<1.06,r^{458}<100\) by integer powering. Thus \(r^{14}+r^7/x+1/n<1.151<1/0.86\), and
\[
 C>44(0.86)-30(1.06)-1.01=5.03,\qquad
 B>n^7/600-32>n^7/700.
\]
This proves the finite result.

### Sharp large-scale stability law

Let \(H=x/\log x\), and put
\[
 G_n(S)=\max_{0<m<L\ \mathrm{protected}}\log\frac{\sigma(m)}{\sigma(L)}.
\]
As \(n\to\infty\), uniformly for \(|S|\le CH\) for any fixed constant \(C>0\), the maximum exists and
\[
 \frac{n}{H}G_n(S)=
 \frac1H\sum_{x<p\le\sqrt2 x,\ p\notin S}
 \left(\frac{n}{p^2}-\frac12\right)+o(1).
 \tag{2}
\]
All sums indexed by primes hereafter are over primes only. We use \(\pi(t)\sim t/\log t\), for instance from P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Corollary 5.2 (5.3), whose two bounds apply together for \(t\ge599\).

**Lower estimate.** Fix \(0<\epsilon<1/2\). Use all the primes summed in (2) as \(P\), say \(a=O(H)\) of them, and take \(b=\lceil a/2+\epsilon H\rceil\) unprotected primes in \(((1-\epsilon)n,n]\) as \(Q\). There are enough since before exclusions the count is asymptotic to \(\epsilon n/\log n\). With empty product allowed,
\[
 \log R\ge (b-a/2)\log n+b\log(1-\epsilon)-a\log\sqrt2
 \ge \epsilon H\log n-O(H).
\]
Hence \(R/[n(|S|+1)]>2^{|S|}\) eventually, giving a multiplier as above for \(d=1\). By (1), multiplying the log gain by \(n\) gives at least
\[
 \sum_{p\in P} n/p^2 - b/(1-\epsilon)-O(1+a/x)
 \ge \sum_{p\in P}(n/p^2-1/2)-O(\epsilon H+1+a/x),
\]
since replacing \(p^2+p+1\) by \(p^2\) costs \(O(1/x)\) per term. The final constant is independent of \(\epsilon\); take the limit then let \(\epsilon\downarrow0\).

**Upper estimate.** Put \(\lambda=\log(1+1/n)/\log n\). The log gain is bounded above by the change in
\(\log f(v)-\lambda\log v\), since \(m<L\). At prime \(p\), step \(k-1\to k\), \(k\ge1\), contributes
\[
 g(p,k)=\log(1+1/(p+\cdots+p^k))-\lambda\log p,
\]
decreasing with \(k\). For \(p>n\) even step one is negative. For \(p\le n\) the last step of \(L\), at \(e=\lfloor\log n/\log p\rfloor\), is nonnegative: this is immediate for \(e=1\), and otherwise the logarithmic benefit is at least
\[
 1/(1+p+\cdots+p^e)>1/(2n)\ge\lambda\log p.
\]
So removals cannot increase this objective. For \(p\le n^{1/3}\) the entire remaining possible benefit is bounded by
\(\sum_{k>e}p^{-k}<2/n\) per prime, hence negligible on scale \(H/n\). For \(n^{1/3}<p\le x\), \(e=2\), and the total is at most \(2\sum_{l>n^{1/3}}l^{-3}=O(n^{-2/3})\) over integers \(l\), by integral comparison.

For \(x<p\le n\), \(e=1\), and steps from the third on similarly total \(O(x^{-2})\) or less in benefit. For \(p\ge\sqrt2 x\) the second step is nonpositive, since \(p+p^2\ge2n+1\) and
\(2\log(1+1/(2n+1))\le\log(1+1/n)\) by squaring. For \(x<p\le\sqrt2 x\),
\[
 n g(p,2)=n/p^2-1/2+O(1/\log n)
\]
uniformly by the logarithm bounds and \(\log p=\frac12\log n+O(1)\). Summing positive parts for unprotected primes only gives the upper bound in (2), since there are \(O(H)\) such primes. This proves (2).

**Consequences.** For \(\alpha\ge0\) fixed, the minimum of \(nG_n(S)/H\) over sets of at most \(\alpha H\) primes, even if restricted to odd primes, tends to
\[
 \int_{\min(1+\alpha,\sqrt2)}^{\sqrt2}(t^{-2}-1/2)\,dt.
\]
Indeed the largest weights are deleted first. Every fixed subinterval \((u,v]\subseteq(1,\sqrt2]\) contains \((v-u+o(1))H\) scaled primes \(p/x\), so deleting up to the indicated cutoff differs from optimal deletion by only \(o(H)\) terms; step-function approximation of the continuous weight gives the integral.

If 2 may also be protected, the fewest primes needed to prevent **every** strict improvement is asymptotic to \((\sqrt2-1)H\). The positive integral below that threshold proves necessity. For sufficiency protect all primes up to \((4n)^{1/3}\) and those in \((x,\sqrt2 x]\). For the remaining primes below or equal to \(x\) the next step has benefit less than \(1/(4n)\), while \(\lambda\log p\ge1/[3(n+1)]\) for large \(n\); all other remaining additions are already ruled out by the upper estimate. Thus no increase is possible, and the count follows from the same prime asymptotic. This blocking statement does not assert sufficiency when 2 must stay free.
