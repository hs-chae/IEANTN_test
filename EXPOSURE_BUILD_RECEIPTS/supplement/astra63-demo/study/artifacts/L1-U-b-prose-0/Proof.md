# Protected valuations and large divisor sums

Write \(L=\operatorname{lcm}(1,\ldots,n)\), with \(n\) a positive integer,
and let \(\sigma\) sum the positive divisors. All logs are natural.

**Result.** Put \(x=\sqrt n\ge9968\) and take either \(b=8\) or \(b=\lfloor x/(132\log x)\rfloor\).
For **any** set \(S\) of at most \(b\) primes (even 2 is allowed), there are
more than \(x^b\) distinct integers \(m\) with
\[
 (1-b/(100n))L<m<L,\qquad v_s(m)=v_s(L)\quad(s\in S),
 \qquad \sigma(m)>(1+b/n)\sigma(L).
\]
In particular \(b\ge8\), giving \(c=8\) even for 8 protected primes.
The fixed choice \(b=8\) follows from the supplied occupancy alone.

The key is to remove **fewer** primes than we double. A prime close to
\(n\) pays for nearly two near \(\sqrt n\) in product size, but losing it
costs only about one such prime's benefit in normalized divisor sum.
The spare product size lets us round while avoiding protected primes.

## A parameter rule

Suppose there are \(k\) available primes in \((x,X]\) and \(d\) in
\((\alpha n,n]\), all outside \(S\), where \(x=\sqrt n\ge2,\ x<X\le\alpha n\),
\(0<\alpha<1\), and \(\alpha n\ge\sqrt n\).
Write \(s=|S|\). Given \(0<w<n\), put
\[
 G=kn/(X(X+1)),\qquad D=d/\alpha,\qquad
 C=G-(D+w)(1+G/n).
\]
If \(C>0\), the same protected conclusion holds with relative size loss
less than \(w/n\), gain greater than \(C/n\), and count at least
\[
 \frac{w(\alpha n)^d}{n\,2^s X^k}-2^s .
\]
Here gain means \(\sigma(m)/\sigma(L)-1\).
For instance, an occupancy premise of \(K\) primes per \((y,\lambda y]\)
for \(y\ge T\), \(\lambda>1\), supplies at least \(jK-s\) available
primes in any band containing \((Y,\lambda^jY]\) for \(Y\ge T\),
by concatenating \(j\) intervals (\(j\) a positive integer). Thus changed inputs can be used directly
or replaced by other prime counts.

Choose the indicated primes, with products \(P,Q\) respectively.
For each integer \(u\) in
\[
 ((1-w/n)Q/P,Q/P)
\]
divisible by none of \(S\), take \(m=(L/Q)Pu\). This is integral, has
the claimed size and valuations, and increases strictly with \(u\).
In an open interval of length \(H\) the count of multiples of any
positive integer \(a\) differs from \(H/a\) by at most one (scale by
\(a\) and round the endpoints). Inclusion-exclusion therefore gives at
least \(H\prod_{p\in S}(1-1/p)-2^s\ge H/2^s-2^s\) choices, as required.

By unique factorization \(h(m)=\sigma(m)/m\) is the product of the sums
\(1+p^{-1}+\cdots+p^{-e}\) over prime powers exactly dividing \(m\);
local factors never decrease on increasing exponents. Every chosen prime
has exponent one in \(L\), since it lies above \(x\) and at most \(n\).
On passing to \(LP/Q\) each \(p\mid P\) thus gives a multiplier
\(1+1/(p(p+1))\); each \(q\mid Q\) gives \(1-1/(q+1)\).
Multiplication by \(u\) cannot lower \(h\). Multiplying the bounds,
using \(\prod(1+a_i)\ge1+\sum a_i\) for nonnegative terms and
\(\prod(1-a_i)\ge1-\sum a_i\) for terms in \([0,1]\) (both by induction),
we obtain
\[
 \frac{\sigma(m)}{\sigma(L)}
 > (1+G/n)(1-(D+w)/n)=1+C/n ,
\]
including the size loss as one of the negative terms.
Indeed the sum of the positive increments is at least \(G/n\), and
the sum of the losses is strictly below \((D+w)/n<1\), the last
inequality following from \(C>0\). This proves the rule.

## Specialization

Use \(X=1.15x,\ \alpha=.92,\ k=10b,\ d=6b,\ w=b/100\),
where \(8\le b\le x\) is an integer and \(s\le b\).
It suffices to find \(11b,7b\) primes in the respective bands before exclusions.
They are disjoint and satisfy all size conditions. We have
\[
 7.56b<G\le10b,\quad D<6.522b,\quad
 C/b>7.56-6.532(1+10/9968)>1 .
\]
Also
\[
 \frac{(\alpha n)^d}{X^k}
 = (x^2\cdot .92^6/1.15^{10})^b>(x^2/8)^b .
\]
Thus the count exceeds \(b x^{2b-2}/(100\cdot16^b)-2^b>x^b\):
indeed \(x^{b-2}\ge(x^{1/2})^b> 2\cdot100\cdot16^b\)
since \(x^{1/2}>99,\ b\ge8\).

For \(b=8\) use the granted occupancy (at least seven primes in
\((y,1.01y]\) for all real \(y\ge9968\)). Starting at \(x\) and \(.92n\)
take respectively 13 and 8 intervals; \(1.01^{13}<1.15\) and
\(.92\cdot1.01^8<1\). This supplies at least 91 and 56 primes, proving the fixed claim.

## Growing protection and gain

Now use the stated floor choice. It lies between 8 and \(x\) since
\(x/\log x\) is increasing here and \(9<\log9968<9.3\)
(for example \(2.71<e<2.72\) by summing through \(1/6!\) and
bounding the tail geometrically, and \(e^{.3}>1.3\)).
We invoke P. Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. 45 (2018), 227–251, Thm. 4.2,
the unconditional row \(k=3,\eta_k=20.83,x_k=2\):
\[
 |\vartheta(t)-t|<20.83t/\log^3 t\quad(t\ge2),\qquad
 \vartheta(t)=\sum_{p\le t}\log p .
\]
For \(t\ge x\) the error is less than \(.029t\). Hence the first band
contains at least
\[
 \frac{(.15-.029\cdot2.15)x}{1.02\log x}>11b
\]
primes since \(\log(1.15x)\le\log x+.15<1.02\log x\).
The second contains at least
\[
 \frac{(.08-.029\cdot1.92)n}{2\log x}>7b .
\]
This proves the result, giving gain of order at least
\(1/(\sqrt n\log n)\) while protecting on the order of
\(\sqrt n/\log n\) arbitrary prime valuations.
