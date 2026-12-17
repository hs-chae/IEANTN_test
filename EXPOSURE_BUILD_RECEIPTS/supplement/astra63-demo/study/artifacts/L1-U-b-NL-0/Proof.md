# Protected improvements of the lcm

Let \(L=\mathrm{lcm}(1,\ldots,n)\), \(x=\sqrt n\), with \(n\) a positive integer.
Write \(\sigma\) for the sum of positive divisors and \(v_p\) for prime exponent.
Call \(m\) a witness of strength \(c\) for a finite set \(S\) of primes if
\[
0<m<L,\qquad v_s(m)=v_s(L)\ (s\in S),\qquad
\sigma(m)>(1+c/n)\sigma(L).
\]
The prime 2 may also be protected. Put \(h=|S|\).

**Transfer theorem.** Suppose the disjoint intervals
\((x,Ax],(n/B,n]\), with \(A,B>1\) and \(Ax<n/B\),
contain respectively at least \(a,b\) primes outside \(S\), for positive integers
\(a,b\). For \(0<d<n\), put
\[
 R=\frac{n^{b-a/2}}{A^a B^b},\qquad
 c=\frac{a}{A^2+A/x+1/n}-bB-\frac{d}{1-d/n}.
\]
If \(c>0\), there are at least
\[
 \left\lfloor\frac{d R}{n\,4^h}\right\rfloor
\]
distinct witnesses of strength \(c\).
In particular, if every \((y,qy]\) with \(y\ge T\) has at least \(K\) primes
(\(q>1\)), one can take \(A=q^i,B=q^j\) for positive integers \(i,j\) with
\(x\ge T,\ AB<x\), and any \(a\le iK-h,b\le jK-h\).
Indeed, concatenate adjacent intervals starting at \(x\) and at \(n/B\).

*Proof.* Choose the stated primes, writing \(P\) for the product of the first
\(a\) and \(Q\) for that of the other \(b\). All have exponent one in \(L\)
since they are above \(x\) and at most \(n\). Form
\[
 D=(L/Q)P,\qquad X=L/D=Q/P>R.
\]
The point of removing extra large primes is to make \(X\) so large that an
arbitrary integer multiplier, avoiding the protected primes, can restore almost
all the size without losing any normalized divisor sum.

Indeed \(F(u)=\sigma(u)/u=\sum_{e\mid u}1/e\) is nondecreasing under
divisibility, and factors over prime powers by unique factorization. Therefore
\[
 \log\frac{F(D)}{F(L)}
 =\sum_{p\ {\rm prime},\,p\mid P}\log\left(1+\frac1{p^2+p}\right)
 -\sum_{r\ {\rm prime},\,r\mid Q}\log(1+1/r)
 \ge \frac1n\left(\frac{a}{A^2+A/x+1/n}-bB\right).
\]
Here \(z/(1+z)\le\log(1+z)\le z\) for \(z>-1\), by integration.

Each half-open block \([u,u+4^h)\) of positive reals contains an integer
avoiding divisibility by all primes in \(S\). Indeed, for each subset the count
of multiples of its product differs from the length divided by that product
by less than one (subtract ceilings). Inclusion-exclusion thus gives a count
strictly above \(4^h\prod_{s\in S}(1-1/s)-2^h\ge0\).
Pack consecutive such blocks into \([(1-d/n)X,X)\); there are at least
the asserted number. For every resulting integer \(k\), \(m=kD\) is positive,
below \(L\), and preserves the protected exponents. Moreover
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(1-d/n)+\log\frac{F(D)}{F(L)}\ge c/n.
\]
Exponentiation gives the strict claim since \(c>0\), and distinct multipliers
give distinct witnesses. This proves the theorem.

**A numerical rule.** Let \(x\ge9968\). If
\((x,1.11x],(n/1.07,n]\) contain at least \(10t,6t\) unprotected primes
respectively, with integer \(t\ge1\), there are at least
\[
 \left\lfloor\frac{(n/5)^t}{10n\,4^h}\right\rfloor
 \quad\text{witnesses of strength }3t/2.
\]
Use the theorem with \(d=1/10\). Indeed
\(1.11^{10}1.07^6<5\),
\(0.81(1.11^2+1.11/9968+1/9968^2)<1\),
and \((8.1-6.42)t-1/9>3t/2\).

**Benchmark.** Use the granted occupancy (seven primes for every real
\(y\ge9968\) with \(q=1.01\)).
Since \(1.01^{10}<1.11\) and \(1.01^6<1.07\), concatenating ten intervals
up from \(x\) and six down from \(n\) gives at least 70 and 42 primes.
Thus even for \(h\le6\) take \(t=6\), giving **\(c=9\)**.
For \(h\le6\) the count is at least \(\lfloor n^5/640000000\rfloor\);
for the requested \(h\le4\) it is at least \(n^4\), since
\(10\cdot5^6\cdot4^4=40000000<n\).

**Growing protection and gain.** Independently of the granted occupancy, for all
\(x\ge9968\) put \(H=x/\log x\) and \(t=\lfloor H/200\rfloor\).
For every \(h\le6t\) there are at least \(n\) witnesses of strength
\(3t/2\). Thus one can protect on the order of \(\sqrt n/\log n\)
arbitrary primes while obtaining a relative gain of order at least
\(1/(\sqrt n\log n)\).

Use P. Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. **45** (2018), 227–251, Corollary 5.3, (5.5), pp. 241–242:
for real \(z\ge5393\) the number of primes \(\pi(z)\) up to \(z\) satisfies
\[
 z/(\log z-1)\le\pi(z)\le z/(\log z-1.112).
\]
Both windows have endpoints in range. With \(u=\log x>9\), using
\(\log 1.11\le0.11\), we get
\[
 \frac{\pi(1.11x)-\pi(x)}x
 \ge \frac{1.11}{u-.89}-\frac1{u-1.112}
 =\frac{.11u-.34432}{(u-.89)(u-1.112)}
 >\frac{.08}u,
\]
since \(.03u>.34432-.08\cdot1.112\). Similarly for \(v=2u\),
\[
 \frac{\pi(n)-\pi(n/1.07)}n
 \ge \frac1{v-1}-\frac1{1.07(v-1.182)}
 =\frac{.07v-.26474}{1.07(v-1)(v-1.182)}
 >\frac{.04}v
\]
by \(v>18\). Thus the counts exceed \(.08H\ge16t\) and
\(.02xH\ge12t\), respectively.
Discarding up to \(6t\) protected primes leaves the required counts.
Now \(x/\log x\) increases here and \(9<\log9968<10\)
(e.g. use \(2.7<e<2.75\) by the exponential series), so \(t\ge4\).
In fact \(t\ge5\) since \(\log9968<9.5\) by \(2.7^{19}>9968^2\).
The numerical rule gives at least
\(\lfloor (n/20480)^5/(10n)\rfloor\ge n\) witnesses:
\(n^3>10\cdot20480^5\) already at \(n=9968^2\).
