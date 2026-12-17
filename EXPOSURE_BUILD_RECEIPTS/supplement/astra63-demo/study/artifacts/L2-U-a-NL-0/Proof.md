# Protected improvement of the initial-segment LCM

Write \(x=\sqrt n,\ L=\mathrm{lcm}(1,\ldots,n)\), with \(n\) integral,
and \(F(b)=\sigma(b)/b\). By unique factorization,
\(F(b)=\prod_p(1+1/p+\cdots+p^{-v_p(b)})\); thus it increases
under divisibility. In \(L\) the exponent is the largest \(j\ge0\)
with \(p^j\le n\); in particular it is one throughout \((x,n]\).

## Exchange with integer completion

Suppose \(x\ge10000\), and \(1<U,V\le1.11\). Let \(S\) be **any**
set of at most \(h\) primes. Suppose there are at least \(a+h,b+h\)
primes respectively in
\[
 (x,Ux],\qquad(n/V,n],
\]
where \(a,b\) are positive integers. Define
\[
 D=x^{2b-a-2} U^{-a} V^{-b},\quad
 A=\frac{a}{U^2+U/x},\quad B=bV.
\]
If \(D>4^h\), there are at least \(D/2^h-2^h\) distinct positive
integers \(m<L\) preserving all valuations on \(S\) and satisfying
\[
 \sigma(m)/\sigma(L)>1+C/n,\qquad
 C=A-(1+B)(1+A/n).
\]
In particular a positive \(C\) gives improvement. For changed occupancy
parameters \(K,T,R\) (at least \(K\) primes in \((y,Ry]\) for every
\(y\ge T\), \(R>1\)), take \(U=R^i,V=R^j\) within the above limits,
\(x,n/V\ge T,\ iK\ge a+h,\ jK\ge b+h\), by adjoining consecutive
half-open intervals for positive integer \(i,j\).

Indeed, choose products \(P,Q\) of respectively \(a,b\) distinct
unprotected primes in these two disjoint intervals. Put \(X=Q/P\);
then \(X/n>D\). Use every integer \(d\) in
\[
 [X-X/n,X)
\]
divisible by no member of \(S\). Their number is at least
\((X/n)\prod_{s\in S}(1-1/s)-2^{|S|}\):
expand the product of the indicators \(1-{\bf1}_{s\mid d}\);
the count of multiples of each subset product differs from length
divided by that product by at most one (subtract ceilings).
This proves the required count. The distinct integers
\(m=dP(L/Q)\) have the desired valuations and
\(1-1/n\le m/L<1\). Before multiplying by \(d\), the ratio of
\(F\)'s relative to \(L\) is
\[
 \prod_{p\mid P}(1+1/(p^2+p))\prod_{q\mid Q}(1-1/(q+1))
 > (1+A/n)(1-B/n)
\]
by expansion for gains and the elementary product bound
\(\prod(1-t_i)\ge1-\sum t_i\) for \(0\le t_i\le1\)
(by induction). Multiplication by \(d\) cannot hurt this comparison,
even with overlapping factors. Including \(m/L\) as another loss
gives the stated strict bound.

## Uniform result

For \(x\ge11562\), let \(r\) be any integer with
\[
 8\le r\le x,\qquad
 \#(x,1.11x]_{\rm primes}\ge11r,\quad
 \#(n/1.11,n]_{\rm primes}\ge7r.
\]
For every \(S\) of size at most \(2r\) there are at least \(32^r\)
witnesses with **\(c=1.6r\)**. Indeed take \(a=9r,b=5r,h=2r\),
\(U=V=1.11\). Then
\[
 D=x^{r-2}/1.11^{14r} > 200^r
\]
since \(r-2\ge3r/4,\ x\ge10^4,\ 1.11^{14}<5\).
Thus the count exceeds \(50^r-4^r\ge32^r\) (binomial expansion).
Also \(7.29r<A<9r,\ B=5.55r\), since
\(0.81(1.11^2+1.11/10000)<1\). Hence
\[
 C/r>7.29-(1/8+5.55)(1+9/10000)>1.6.
\]

By the supplied unconditional occupancy result (\(K=9,T=11562,R=1.01\)),
ten consecutive intervals from each lower endpoint suffice for \(r=8\):
\(1.01^{10}<1.11\). This gives **\(c=12.8\)** and at least
\(2^{40}\) witnesses, even protecting sixteen primes including possibly 2.

In fact one may take
\[
 r=\max\{8,\lfloor x/(200\log x)\rfloor\}.
\]
Here and below the only further prime input is P. Dusart, *Explicit
estimates of some functions over primes*, Ramanujan J. 45 (2018),
227–251, Corollary 5.2, inequality (5.3):
for \(z\ge599,\ l=\log z\),
\[
 1+1/l\le\pi(z)l/z\le1+1.2762/l.
\]
For \(z\ge11562\), \(l>9\) and \(0<\log(1.11)<0.11\); hence
\[
 \frac{\pi(1.11z)-\pi(z)}{z/l}
 \ge 1.11(1-.11/l)(1+1/l-.11/l^2)-1-1.2762/l
 >.06
\]
using \(1/(1+t)\ge1-t\) and
\(.11-.3862/9-.2442/81>.06\).
Apply this at both lower endpoints, since \(z/\log z\) is increasing
there and \(.06>11/200\).

## Sharp asymptotic protection profile

Let \(M=x/\log x\). For each fixed real \(\alpha\ge0\), define
\[
 H(n)=\min_{|S|\le\lfloor\alpha M\rfloor}
 \max_{\substack{1\le m<L\\v_s(m)=v_s(L)\ (s\in S)}}
 \log(\sigma(m)/\sigma(L)).
\]
One may either allow all primes or only odd primes in the minimum.
For large \(n\) these extrema exist: only primes up to \(L\) matter
and there are unprotected primes below \(n\) to remove, by (5.3).
Then
\[
 \lim_{n\to\infty}\frac nM H(n)
 =\int_{\min(1+\alpha,\sqrt2)}^{\sqrt2}(u^{-2}-1/2)\,du .
\]
Thus the improvement at this scale disappears at protection density
\(\sqrt2-1\) in units of \(M\).

For details, (5.3) gives \(\pi(z)\sim z/\log z\), so on any fixed
interval \((c,d]\subset(0,\infty)\) with \(c>0\) the number of
primes \(p\) with \(p/x\) there is \((d-c+o(1))M\).
Consequently sums of continuous weights on \([c,d]\) over these
primes, divided by \(M\), converge to the corresponding integral
(by upper and lower step sums). Deleting the first
\(\lfloor\alpha M\rfloor\) primes from the band \((x,\sqrt2 x]\),
or all if fewer, therefore leaves the integral starting at
\(\min(1+\alpha,\sqrt2)\): the discrepancy from cutting there is
\(o(M)\) primes, of bounded weight.

For the upper bound protect exactly that deleted segment. Set
\(\lambda=1/((n+1)\log n)\) and \(G(k)=\log F(k)-\lambda\log k\).
Then \(\log(\sigma(m)/\sigma(L))\le G(m)-G(L)\).
The increment in \(\log F\) at the \(j\)-th copy of \(p\) is
\[
 g_{p,j}=\log\left(1+\frac{p^{-j}}{1+\cdots+p^{-(j-1)}}\right),
 \quad (1-1/p)p^{-j}\le g_{p,j}\le p^{-j}
\]
by \(t/(1+t)\le\log(1+t)\le t\) (integrate \(1/(1+t)\)).
No removal from \(L\) pays in \(G\):
for \(p\le x\) the increment is at least \(1/(2n)\ge\lambda\log p\),
and for \(x<p\le n\) it is at least \(1/(p+1)\ge\lambda\log p\).
For \(p>n\) even the first copy cannot pay since \(p\ge n+1\).

Additional copies at \(p\le x\) contribute at most \(o(M/n)\)
in total: for \(p\le n^{1/3}\) the whole new geometric tail is
at most \(2/n\) per prime, and above that up to \(x\) it is at
most \(2/p^3\), summing to \(O(n^{-2/3})\) even over integers
by integral comparison. Third and later copies above \(x\) similarly
give \(O(x^{-2})\). For second copies above \(x\), positive tilted
increments require \(p^2<2(n+1)\), adding at most one extra prime
beyond the band for large \(n\), worth \(O(1/n)\).
Uniformly in the band,
\[
 n(g_{p,2}-\lambda\log p)=(p/x)^{-2}-1/2+o(1).
\]
The main term is nonnegative, so summing positive parts over
unprotected primes proves the upper bound.

Conversely, if \(\alpha<\sqrt2-1\), take any allowed \(S\) and form
\(P\) from the first
\(a=\pi(\sqrt2 x)-\pi(x)-\lfloor\alpha M\rfloor\)
unprotected band primes. Their sum of weights \((p/x)^{-2}\)
is at least that for the last \(a\) band primes by monotonicity.
Fix \(0<\epsilon<1/4\); choose \(b=\lceil(1/2+\epsilon)a\rceil\)
unprotected primes in \(((1-\epsilon)n,n]\) for \(Q\), possible
since their supply is asymptotic to \(\epsilon n/\log n\)
before exclusions. Now
\[
 \log(Q/P)\ge (b-a/2)\log n+b\log(1-\epsilon)-a\log\sqrt2.
\]
Since \(a/M\to\sqrt2-1-\alpha>0\), this ensures \(X/n>4^{|S|}\)
eventually, uniformly. Use exactly the integer completion above
(the counting argument needs no upper limits on \(U,V\)).
The log size loss is at most \(2/n\); the log \(F\) loss on
removals is at most \(b/((1-\epsilon)n)\), and each addition
earns \(((p/x)^{-2}+o(1))/n\) uniformly. Thus the lower limit is
at least the asserted integral with \(1/2\) in its integrand
replaced by \((1/2+\epsilon)/(1-\epsilon)\). Send \(\epsilon\)
to zero.

Finally for \(\alpha\ge\sqrt2-1\), remove
\(b=\lceil(2+\alpha)M/\sqrt{\log n}\rceil\) unprotected primes
in \((n/2,n]\) (again by (5.3)) and take \(P=1\). Then
\(b=o(M)\) but \(b\log(n/2)-\log n>|S|\log4\) eventually.
The same completion loses at most \((2+2b)/n=o(M/n)\)
in log ratio, proving the remaining lower bound.
