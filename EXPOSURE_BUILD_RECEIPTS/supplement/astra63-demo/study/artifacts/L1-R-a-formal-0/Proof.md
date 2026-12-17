# Improving the divisor sum below an LCM with fixed valuations

Write \(L=\operatorname{lcm}(1,\ldots,n)\), and let \(\sigma\) sum all positive divisors.
For every integer \(n\ge9968^2\) and every set \(S\) of at most four primes
(even 2 is allowed), **at least \(10^{15}\) distinct integers** \(0<m<L\)
have all the same valuations as \(L\) on \(S\) and satisfy
\[
\sigma(m)>(1+35/n)\sigma(L).
\]
The only prime input needed here is the given unconditional occupancy:
at least seven distinct primes in \((y,1.01y]\) for every real \(y\ge9968\).
No RH is needed.

## Transfer theorem

More generally assume occupancy \(K\ge1\) in \((y,ry]\) for real \(y\ge T\),
where \(r>1,T\ge2\). Put \(x=\sqrt n\ge T\), let \(|S|\le k\), and
choose positive integers \(a,b\) with \(2b\ge a\). Set
\[
d_i=\lceil(k+i)/K\rceil,\quad A=r^{d_a},\quad B=r^{d_b}.
\]
Require \(AB<T\). Define
\[
 E=\sum_{i=1}^a d_i+\sum_{i=1}^b d_i,\quad
 G=\sum_{i=1}^a\frac1{r^{2d_i}+A/T+1/T^2},\quad
 D=\sum_{i=1}^b r^{d_i}.
\]
For \(0<\eta<T^2\), every positive
\[
 c\le G-D-\frac{\eta}{1-\eta/T^2}
\]
works in place of 35 with a number of solutions strictly greater than
\[
 2^{-k}\eta x^{2b-a-2}r^{-E}-2^k.
\]
Here and below the protected primes need not divide \(L\).

Indeed, take the first \(a\) primes outside \(S\) above \(x\), denoted \(p_i\)
in increasing order, and the largest \(b\) primes outside \(S\) up to \(n\),
denoted \(q_i\) in decreasing order. Consecutive disjoint ratio-\(r\)
intervals upwards from \(x\) and downwards from \(n\) give
\[
 x<p_i\le xr^{d_i},\qquad n/r^{d_i}<q_i\le n,
\]
since \(n/B>Ax\ge T\). Thus both lists are disjoint and all exponents in
\(L\) there are one, by the prime power description of the LCM.

Put \(X=\prod q_i/\prod p_i>x^{2b-a}r^{-E}\),
\(M=L/X\), and \(F(u)=\sigma(u)/u=\sum_{d\mid u}1/d\).
This function is nondecreasing under divisibility and factors over prime
powers by unique factorization. With natural logarithms,
\[
 \log\frac{F(M)}{F(L)}
 =\sum_i\log\left(1+\frac1{p_i^2+p_i}\right)
 -\sum_i\log(1+1/q_i)\ge (G-D)/n
\]
by \(z/(1+z)\le\log(1+z)\le z\) for \(z\ge0\), by integration.

Take **any** integer \(h\) in \([X(1-\eta/n),X)\) avoiding divisibility
by every prime in \(S\). Then \(m=Mh\) meets the size and valuation
conditions. Also
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(h/X)+\log\frac{F(M)}{F(L)}
 \ge \frac1n\left(G-D-\frac{\eta}{1-\eta/T^2}\right)
\]
by integration again. Exponentiating gives the strict claim.
In any half-open interval of length \(H\) the count of such integers differs
from \(H\prod_{s\in S}(1-1/s)\) by at most \(2^k\):
apply inclusion-exclusion, counting multiples of each subset product
with error at most one. The product is at least \(2^{-k}\).
Taking \(H=\eta X/n\) proves the multiplicity since different multipliers
give different answers.

## Numerical specialization

Use \((K,r,T,k,a,b,\eta)=(7,101/100,9968,4,178,94,1/20)\).
Here \(d_a=26,d_b=14,AB<2,E=3184\), and
\[
 G>136.73,\quad D<101.64,\quad 9968^8/r^{3184}>10^{18}.
\]
For reproducibility, the following finite rational arithmetic suffices to
verify these rounded comparisons (floor and ceiling as usual):
    
    u = v = e = 0
    for j = 1,...,26:
        l = min(7,max(0,182-7*(j-1))) - (4 if j==1 else 0)
        t = min(7,max(0,98-7*(j-1))) - (4 if j==1 else 0)
        e += j*(l+t)
        u += floor(10^6*l/(r^(2*j)+r^26/9968+1/9968^2))
        v += ceil(10^6*t*r^j)
    check e == 3184 and u > 136730000 and v < 101640000
    check 9968^8*100^3184 > 10^18*101^3184

The weights count the indices with \(d_i=j\). Thus the rounding cost
in the gain is less than 0.051, and the multiplicity exceeds
\(10^{18}/320-16\), proving the assertion.

## Further consequence: sharp asymptotic gain and protection threshold

Put \(t=x/\log x\), \(I=(x,\sqrt2 x]\), and \(w(u)=u^{-2}-1/2\).
Let \(R(n,S)\) be the maximum of \(\sigma(m)/\sigma(L)\) for positive
integers below \(L\) respecting the valuations. As \(n\to\infty\), uniformly
for \(|S|\le Ct\) for each fixed \(C>0\), the feasible set is nonempty and
\[
 n(R(n,S)-1)=\sum_{p\in I,\ p\notin S}w(p/x)+o(t)                 \tag{1}
\]
where sums over \(p\) are over primes. We use only the unconditional
prime number theorem \(\pi(y)\sim y/\log y\), for instance immediate from
P. Dusart, “Explicit estimates of some functions over primes,” Ramanujan J.
45 (2018), 227–251, Corollary 5.2, (5.3) (both bounds for \(y\ge599\)).

**Upper bound.** Put \(\lambda=1/((n+1)\log n)\). As \(m<L\) and
\(\lambda<1\), the log ratio for \(\sigma\) is strictly less than the change
in \(\log F(u)-\lambda\log u\) from \(L\) to \(m\). The increment in
\(\log F\) on reaching exponent \(j\ge1\) at \(p\) is
\[
 f_j=\log(1+1/(p+\cdots+p^j)),\qquad
 (1+p+\cdots+p^j)^{-1}\le f_j\le p^{-j}.
\]
Removing any step present in \(L\) cannot help: for \(j=1\)
we have \(f_j\ge1/(n+1)\), and for \(j\ge2\) we have
\(f_j\ge1/(2n)\) and \(p\le x\), so always \(f_j\ge\lambda\log p\).
For \(p>n\) no added step helps since \(1/p\le1/(n+1)\).
For \(x<p\le n\) only the second step can help for large \(n\),
since \(p^{-3}<1/(2(n+1))\); even that step cannot help above
\(\sqrt{2n}\), since \(p^2+p>2(n+1)\). In \(I\),
\[
 n(f_2-\lambda\log p)=w(p/x)+O(1/\log n)
\]
uniformly by the two log bounds. Taking positive parts retains this
estimate, and \(I\) contains \(O(t)\) primes.

For \(p\le x\) the total additional log gain before subtracting costs is
at most \(2/n\) per prime by the geometric tail starting at the first
power exceeding \(n\). For \(p>n^{1/3}\) in this group it is at most
\(2/p^3\). Splitting there and bounding the latter sum by the integral
test gives \(O(n^{-2/3})=o(t/n)\). This proves the upper estimate for
\(n\log R\).

**Attainment to first order.** Raise all \(a\) unprotected primes in
\(I\) by one, and drop the largest
\[
 b=\lceil a/2+t/\sqrt{\log n}\rceil
\]
unprotected primes up to \(n\). These are uniformly \((1+o(1))n\):
every fixed interval \(((1-\epsilon)n,n]\) with \(0<\epsilon<1\)
contains asymptotically \(\epsilon n/\log n\) primes, dominating
\(b+|S|=O(t)\). Thus the lists are disjoint, and for the same ratio
\(X\) as before,
\[
 \log X\ge b\log(n/2)-a\log(\sqrt2 x)
 \ge t\sqrt{\log n}-O(t).
\]
Consequently \(X/n>4^{|S|}\) eventually, so inclusion-exclusion gives
a multiplier as before with \(\eta=1\). The rounding costs \(O(1/n)\)
in the log ratio. Each raised prime contributes
\((p/x)^{-2}+o(1)\) to \(n\) times the log gain in \(F\), each dropped
one costs \(1+o(1)\), uniformly. Since \(b=a/2+o(t)\) this proves the
matching lower bound, even when \(a=0\). As \(t/n\to0\), exponentiation
now gives (1).

In particular, for fixed \(\alpha\ge0\),
\[
 \min_{|S|\le\alpha t}\frac n t(R(n,S)-1)
 \longrightarrow \int_{\min(1+\alpha,\sqrt2)}^{\sqrt2} w(u)\,du .
\]
Indeed the smallest primes in \(I\) have the largest weights, so delete
those first. Counts divided by \(t\) in any fixed scaled subinterval
\((ux,vx]\) tend to \(v-u\) by the prime number theorem; thus this
deletion differs from cutting at the indicated lower endpoint by
\(o(t)\) terms, and partitioning into fixed subintervals then shrinking
the mesh proves the integral by continuity. The same limit holds with
only odd protections. For fixed bounded protection the gain is therefore
asymptotic to \((3-2\sqrt2)/(\sqrt n\log n)\).

If 2 may also be protected, the minimum number of protections blocking
**every** strict improvement is asymptotic to \((\sqrt2-1)t\).
The positive integral below this threshold proves necessity to first
order. For sufficiency protect all primes in \(I\) and all primes up to
\(2n^{1/3}\), together numbering \((\sqrt2-1+o(1))t\). For the remaining
primes at most \(x\), each additional step has
\(f_j\le p^{-3}<1/(8n)<\lambda\log p\) for large \(n\).
Thus no step helps in the upper-bound comparison, which was strict.
