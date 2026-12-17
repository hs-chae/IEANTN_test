# Stability of the divisor sum at a least common multiple

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(x=\sqrt n\), and call a positive integer admissible if it agrees with L in valuation at each prime in a given finite set S. All logarithms are natural. No Riemann hypothesis is needed.

**Explicit result.** For every integer \(n\ge11562^2\), for **any 36 primes or fewer**, there are more than \(n^{18/5}\) distinct admissible integers m with
\[
 (1-0.9/n)L<m<L,\qquad \sigma(m)>(1+6/n)\sigma(L).
\]
This uses only the granted occupancy result for real \(y\ge11562\): at least nine primes in \((y,1.01y]\). A growing version and a sharp asymptotic protection threshold follow below.

## Exchange principle

Suppose \(x\ge 2\), \(A>1,\ 0<B<1,\ Ax<Bn\). Suppose the intervals
\((x,Ax],(Bn,n]\) contain respectively at least \(r+s,t+s\) primes, where r,t are positive integers, s a nonnegative integer, and \(|S|\le s\). Put
\[
 R=(Bn)^t/(Ax)^r,\qquad a=r/(A^2+A/x),\qquad b=t/B .
\]
For any \(0<d<n\), if \(c=a-(b+d)(1+a/n)>0\), there are at least
\[
 \frac{dR}{n(s+1)}-2^s
\]
distinct admissible m in \(((1-d/n)L,L)\) with \(\sigma(m)>(1+c/n)\sigma(L)\).

Indeed take r and t primes outside S from the respective intervals and let their products be P and Q. All have exponent one in L, since \(v_p(L)=\lfloor\log n/\log p\rfloor\). Take
\[
 m=(L/Q)Pu,\qquad (1-d/n)Q/P<u<Q/P
\]
with integer u divisible by no member of S. These m are distinct, integral, admissible and in the required interval. In an open interval of length H the number of multiples of a positive integer h differs from H/h by at most one (by rounding the endpoints). Expanding the product of the indicators of nondivisibility thus counts at least
\(H\prod_{p\in S}(1-1/p)-2^{|S|}\)
such u; the product is at least \(1/(s+1)\) since prime number i in increasing order in S is at least i+1. Here \(H>dR/n\).

By factoring divisors, \(\sigma(m)/m\) is the product of local sums \(h_p(e)=\sum_{j=0}^e p^{-j}\). Removing each q in Q costs a factor \(q/(q+1)\ge1-1/(Bn)\); raising each p in P gives a factor \(1+1/[p(p+1)]\). The multiplier u can only help these local sums. Products of factors \(1+z_i\) for nonnegative z are at least one plus their summed increments; products of \(1-z_i\) for z in [0,1] are at least one minus their summed decrements, both by induction. Including the size factor gives
\[
 \sigma(m)/\sigma(L)>(1+a/n)(1-(b+d)/n)=1+c/n .
\]

## Numerical transfer

For \(x\ge10000\), take \(A=1.15,B=0.90\). For any integer \(10\le k\le x\), it suffices to have **7k and 5k** primes respectively in the intervals. Then up to \(2k\) protections are allowed, with more than \(n^{k/5}\) witnesses, taking \(d=k/20\) and guaranteeing \(c\ge k/3\).

Indeed use \(r=5k,t=3k,s=2k\). Then \(3.75k<a<5k,\ b<3.34k,\ a/n<0.001\), so \(c>k/3\). Also
\[
 R=(xB^3/A^5)^k>(x/3)^k>n^{2k/5},
\]
since \(n^{1/10}>6\). The count exceeds
\[
 n^{2k/5-1}/60-4^k\ \ge\ n^{3k/10}/60-4^k>n^{k/5}
\]
by \(6^k>120\) and \(n^{1/5}>4\).

Thus if at least K primes occur in every \((y,wy]\) for real \(y\ge T\), \(w>1\), one may take any such k satisfying
\[
 7k\le K\lfloor\log A/\log w\rfloor,\qquad
 5k\le K\lfloor\log(1/B)/\log w\rfloor
\]
when \(x\ge\max(T,10000)\). Just concatenate disjoint intervals starting at x and Bn respectively. For the granted data, \(1.01^{14}<1.15\) and \(0.90\cdot1.01^{10}<1\), giving k=18 as claimed.

## Growing protection

For the next conclusions use also P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. **45** (2018), 227–251, Corollary 5.2, (5.3):
\[
 1+1/\log z\le\pi(z)\log z/z\le 1+1.2762/\log z\qquad(z\ge599),
\]
where \(\pi\) counts primes up to its argument. This unconditional estimate alone allows the numerical transfer with
\(k=\lfloor x/(70\log x)\rfloor\) throughout \(x\ge10000\).
Indeed with \(l=\log x>9\), the first count divided by \(x/l\) is at least
\[
 1.15\left(1-.15/l+(1-.30/l)/l\right)-1-1.2762/l>.10
\]
by \(\log A<.15\) and \((1+u)^{-j}\ge1-ju\) for \(u\ge0,j=1,2\) (convexity). With \(h=\log n>18\), the second divided by \(n/h\), using \(\log B>-.2\), is at least
\[
 1-.9(18/17.8)(1+1.2762/17.8)>.02.
\]
Thus the counts suffice since \(.02n/h>5x/(70l)\); k is at least 10 by monotonicity of \(x/\log x\) and \(\log 10000<10\). Elementary numerical log bounds here follow for example from \(2.7<e<2.72\) by the exponential series (sum through degree six and bound the tail by a geometric series of ratio 1/8), and \(e^u\ge1+u\).

## Sharp limiting law

Fix \(\alpha\ge0\), write \(N=x/\log x\), and let S range over at most \(\lfloor\alpha N\rfloor\) primes. Even if restricted to odd primes, the following limit is the same:
\[
 \lim_{n\to\infty}\ \min_S\ \max_{0<m<L\ {\rm admissible}}
 \frac nN\left(\frac{\sigma(m)}{\sigma(L)}-1\right)
 =
 \int_1^{\sqrt2}\mathbf1_{z>1+\alpha}(z^{-2}-1/2)\,dz .
\]
Here include the option of **zero gain** in the maximum (so a blocked improvement scores zero). Moreover, allowing all primes, the *minimum* number needed to block every strict improvement is
\((\sqrt2-1+o(1))N\).

The cited estimate implies that for fixed \(0<u<v\) the number of primes in \((ux,vx]\) is \((v-u+o(1))N\). Consequently sums over such primes of a continuous weight at p/x, divided by N, converge to its integral: sandwich using the minimum and maximum on each subinterval of a finite partition, then refine. The same counting statement holds at scale n with normalization \(n/\log n\).

**Lower bound.** Suppose \(1+\alpha<\sqrt2\). Use as P all unprotected primes in \((x,\sqrt2 x]\), their number r lying between a fixed positive multiple of N and \(2N\) for large n. Fix \(0<\delta<1/4\); take \(t=\lceil(1/2+\delta)r\rceil\) unprotected primes in \(((1-\delta)n,n]\) for Q, possible by the count at scale n. Use the exchange with d=1. Indeed
\[
 \log(Q/P)\ge(t-r/2)\log n+t\log(1-\delta)-r\log\sqrt2
 \ge (\delta/2)r\log n
\]
eventually, so the interval count \((Q/P)/(n(|S|+1))-2^{|S|}\) is positive uniformly. Keeping the individual gains instead of bounding them by the smallest, the same product proof yields
\[
 \frac nN(\sigma(m)/\sigma(L)-1)
 \ge \frac1N\sum_{p\mid P}((p/x)^{-2}-1/2)-O(\delta)-o(1).
\]
Indeed replace a by \(\sum n/[p(p+1)]\), with error at most r/x from using \((p/x)^{-2}\); \(b=t/(1-\delta)=r/2+O(\delta r+1)\), and the product error after scaling is \(O(N/n)\). The sum is smallest when the earliest primes are protected since the weight is decreasing and nonnegative. Discarding the first \(\lfloor\alpha N\rfloor\) terms is equivalent up to \(o(N)\) in the sum to cutting at \((1+\alpha)x\), by the count above. Taking a lower limit then letting \(\delta\downarrow0\) proves the assertion in this direction, the other range being trivial.

**Upper bound.** Charge each unit increase in log size a price
\(\lambda=1/((n+1)\log n)\) in log normalized divisor sum. More precisely, for each p at exponent e consider
\[
 F_p(e)=\log h_p(e)-\lambda e\log p.
\]
For \(m<L\) the log divisor-sum ratio is at most the sum of changes in these functions, since the omitted term is \((1+\lambda)\log(m/L)<0\). The increment at step \(j-1\to j\) before charging is
\[
 D_p(j)=\log(1+1/(p+\cdots+p^j)),
\]
decreasing in j. For \(a_p=v_p(L)\ge1\), \(D_p(a_p)\ge 1/(1+p+\cdots+p^{a_p})\) by integration. If \(a_p=1\) this is at least \(1/(n+1)\); otherwise it exceeds \(1/(2n)\) while \(\log p\le(\log n)/2\). Thus decreasing any exponent never helps the charged sum.

For increases, \(D_p(j)\le p^{-j}\). For \(p\le2n^{1/3}\) all increases together per prime contribute at most \(2p^{-a_p-1}<2/n\), hence a total \(o(N/n)\). For \(2n^{1/3}<p\le x\) the next increment is less than \(1/(8n)\), below price \(\lambda\log p\) for large n. For \(p>n\) it is at most \(1/(n+1)\), also below price. For \(2x<p\le n\) it is below \(1/(4n)\), again below price. In \((x,2x]\) only the step to exponent two can help for large n (later gains are at most \(x^{-3}\)); its positive charged part is at most
\[
 n^{-1}\left(\max(0,(p/x)^{-2}-1/2)+1/(2(n+1))\right).
\]
Protect the first \(\lfloor\alpha N\rfloor\) primes above x. Summing the bound gives at most the stated integral plus \(o(1)\) after scaling, by the same cutoff argument (truncate at 2 if necessary). Exponentiating preserves this upper bound on the scaled gain because \(N/n\to0\). This proves the limit.

Finally, protect every prime up to \(2n^{1/3}\) and every prime in \((x,Cx]\) for fixed \(\sqrt2<C<2\). Even the remaining steps to exponent two have gain below price since \(1/C^2<1/2\). Thus every smaller admissible integer has strictly smaller divisor sum. This costs \((C-1+o(1))N\) protections, so letting C decrease to \(\sqrt2\) and using positivity of the limiting law below threshold proves the blocking assertion.
