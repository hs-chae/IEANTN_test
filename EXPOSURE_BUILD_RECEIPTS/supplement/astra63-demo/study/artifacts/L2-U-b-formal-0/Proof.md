# Increasing the divisor sum while fixing prime exponents

Write \(L=L_n=\operatorname{lcm}(1,\ldots,n)\), and let \(\sigma\) sum the positive divisors. For a set of primes \(S\), call \(m\) admissible if it is an integer with \(0<m<L\) and \(v_s(m)=v_s(L)\) for every \(s\in S\).

**Results.** For every integer \(n\ge11562^2\):

* For any at most **seven** protected primes, more than \(n^2/25\) admissible integers satisfy
\[
 \sigma(m)>(1+20/n)\sigma(L).
\]
* Put \(x=\sqrt n,\ k=\lfloor x/(160\log x)\rfloor\) (natural logs). For any at most \(3k\) protected primes, more than \(n^{k/2}\) admissible integers satisfy
\[
 \sigma(m)>(1+k/(5n))\sigma(L).
\]

In particular 2 may be protected and there is no upper bound on a protected prime.

## Transfer theorem

Take \(n\ge 4,\ x=\sqrt n,\ U,V>1,\ UV<x,\ |S|\le h\), with \(h\) a nonnegative integer. Suppose
\[
 (x,Ux],\quad (n/V,n]
\]
contain at least \(r+h,d+h\) primes respectively, for positive integers \(r,d\). For example, given at least \(K\) primes in every \((y,by]\) for real \(y\ge T\), \(b>1\), take \(U=b^i,V=b^j\) or larger, with positive integers \(i,j\), \(x,n/b^j\ge T,\ iK\ge r+h,\ jK\ge d+h\). Indeed one can concatenate disjoint intervals starting at \(x\) and \(n/b^j\), respectively.

Set
\[
 A=\frac r{U^2+U/x},\quad B=dV,\quad
 H=\frac{n^{d-r/2}}{U^r V^d}.
\]
For \(0<t<n,\ B<n\), if
\[
 0\le c\le A-(B+t)(1+A/n),
\]
then more than
\[
 \frac{tH}{n(h+1)}-2^h
\]
admissible integers satisfy \(\sigma(m)>(1+c/n)\sigma(L)\), even with \(m>(1-t/n)L\).

**Proof.** Choose \(r,d\) primes outside \(S\) in the respective intervals, with products \(P,Q\). The intervals are disjoint and every chosen prime is greater than \(x\) and at most \(n\), hence occurs exactly once in \(L\). First form \(D=LP/Q\). The function \(F(a)=\sigma(a)/a=\sum_{e\mid a}1/e\) is multiplicative by unique factorization and is nondecreasing under divisibility by inclusion. Thus
\[
 \frac{F(D)}{F(L)}
 =\prod_{p\mid P}\left(1+\frac1{p(p+1)}\right)
 \prod_{q\mid Q}\left(1-\frac1{q+1}\right)
 \ge (1+A/n)(1-B/n).
\]
Indeed the individual increments are at least \(1/(nU^2+xU)\) and the decrements at most \(V/n\); the product bounds by one plus or minus the respective sums follow by induction.

The size lost in forming \(D\) provides room for an **arbitrary** integral multiplier avoiding \(S\). Take every integer \(a\) in
\[
 ((1-t/n)Q/P,Q/P)
\]
not divisible by any member of \(S\). Then \(m=aD\) is admissible and
\[
 \frac{\sigma(m)}{\sigma(L)}
 =\frac{m}{L}\frac{F(m)}{F(L)}
 >(1+A/n)(1-(B+t)/n)\ge1+c/n .
\]
No coprimality of \(a\) with \(D,P,Q\) is required. In an open interval of length \(w\), the count of multiples of any positive integer \(e\) differs from \(w/e\) by at most one, by rounding the endpoints. Inclusion-exclusion therefore gives at least
\(w\prod_{s\in S}(1-1/s)-2^{|S|}\)
allowed integers. The \(i\)-th smallest protected prime is at least \(i+1\), so the product is at least \(1/(h+1)\) by telescoping. Here \(w=tQ/(nP)>tH/n\), and different multipliers give different integers. This proves the theorem.

## Fixed protection

Use the granted unconditional occupancy statement with \(T=11562,\ b=1.01,\ K=9\). Take
\[
 i=13,\ j=8,\ U=1.139,\ V=1.083,\quad
 r=110,\ d=59,\ h=7,\ t=1/2 .
\]
Then \(iK=117,\ jK=72\ge66,\ n/b^j>x\ge T\). The following rational comparisons follow by multiplication:
\[
 b^{13}<U,\quad b^8<V,\quad UV<2,\quad
 U^{110}V^{59}<200000000,\quad
 84.7(U^2+U/11562)<110 .
\]
Thus \(84.7<A<110,\ B=63.897\), and since \(n\ge133679844\),
\(A-(B+t)(1+A/n)>84.7-64.4(1+110/10^8)>20\).
The multiplicity bound exceeds
\[
 \frac{n^3}{3200000000}-128>n^2/25 .
\]

## Growing protection

We use only the unconditional bound
\[
 |\vartheta(z)-z|<3.965z/\log^2 z\quad(z\ge2),\qquad
 \vartheta(z)=\sum_{p\le z,\ p\ {\rm prime}}\log p ,
\]
from P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. **45** (2018), 227–251, Theorem 4.2, row \(k=2,\ x_k=2\), DOI 10.1007/s11139-016-9839-4.

Take \(U=1.2,\ V=1.1,\ r=10k,\ d=6k,\ h=3k,\ t=k/10\).
We have \(9<\log11562<10\) (for instance \(2.7<e<2.8\) by the exponential series through degree four with the tail bounded by a geometric series of ratio \(1/6\) starting at degree five). Hence \(k\ge7\) by monotonicity of \(x/\log x\), and \(k/n<10^{-6}\) since \(160x\log x>10^6\). We have \(UV<x\) and
\[
 \vartheta(Ux)-\vartheta(x)>
 x(0.2-2.2\cdot4/81)>0.09x .
\]
Since \(\log(Ux)<1.03\log x\) by \(\log(1+u)\le u\) for \(u>0\), the count exceeds \(0.09x/(1.03\log x)>13k\). Also \(\log(n/V)>17\), so
\[
 \vartheta(n)-\vartheta(n/V)>
 n(1-1/V-2\cdot4/17^2)>0.06n .
\]
Dividing by \(2\log x\) gives more than \(9k\) primes. Now
\(6.93k<A<10k\) since \(U^2+U/x<1.441\) and \(6.93\cdot1.441<10\);
\(B=6.6k\). Thus the allowed upper endpoint for \(c\) exceeds
\(k(6.93-6.7(1+10^{-5}))>k/5\).

Finally \(U^{10}V^6<12\), so the count exceeds
\[
 \frac{(n/12)^k}{40n}-8^k> n^{k/2}.
\]
Indeed \((x/12)^k>80x^2\) since \(k\ge7,\ x\ge11562\), and \(8^k<x^k\). This proves both assertions.
