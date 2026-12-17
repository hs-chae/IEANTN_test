# Protected divisors and the LCM

Write \(L=\operatorname{lcm}(1,\ldots,n)\) and \(\sigma\) for the sum of positive divisors. We use the granted input that for every real \(y\ge9968\), \((y,1.01y]\) contains at least seven different primes.

**Result.** For every integer \(n\ge9968^2\) and any set \(S\) of primes, there are at least \(n^4\) different positive integers \(m\) satisfying
\[
 (1-1/(2n))L\le m<L,\qquad
 v_s(m)=v_s(L)\ (s\in S),\qquad
 \sigma(m)>(1+c/n)\sigma(L)
\]
in each of the following regimes:
\[
 (|S|\le7,\ c=30),\qquad (|S|\le70,\ c=4).
\]
Even 2 may be protected.

### Transfer theorem

Let \(T>1,R>1\), and suppose \((y,Ry]\) contains at least \(K\) primes for every real \(y\ge T\), with \(K\) a positive integer. Take integers \(u,v\ge1,\ h\ge0\), \(x=\sqrt n\ge T\) with \(n\) integral, and \(|S|\le h\). Choose nondecreasing positive integer lists \(a_i\) of length \(u\) and \(b_j\) of length \(v\), indexed from 1, with
\[
 K a_i\ge h+i,\quad K b_j\ge h+j,\quad R^{a_u+b_v}\le x.
\]
Define
\[
 A=\frac{\sum_i R^{-2a_i}}{1+1/T},\quad B=\sum_j R^{b_j},
 \quad E=\sum_i a_i+\sum_j b_j,\qquad
 D=A-B-d-\frac{A(B+d)}{n}.
\]
For \(0<d<n\) and \(D\ge0\), the number of positive \(m\) in
\([(1-d/n)L,L)\) preserving every specified valuation and with
\(\sigma(m)>(1+D/n)\sigma(L)\) is at least
\[
 \frac{d\,x^{2v-u}}{n(h+1)R^E}-2^h .
\]
In fact one may replace \(L\) everywhere in this assertion by any positive integer \(N\) having valuation one at every prime in \((x,R^{a_u}x]\) and \((n/R^{b_v},n]\).

**Proof.** In the first range take the first \(u\) primes outside \(S\) in increasing order, and in the second take the first \(v\) outside \(S\) in decreasing order. Indeed the first \(a_i\) consecutive intervals of ratio \(R\) going up from \(x\) supply at least \(Ka_i\) primes, and similarly the first \(b_j\) going down from \(n\) supply \(Kb_j\); the intervals are open on the left, closed on the right, with lower endpoints at least \(T\). Thus the selected primes satisfy
\[
 x<p_i\le R^{a_i}x,\qquad n/R^{b_j}<q_j\le n .
\]
The ranges are disjoint by hypothesis. All selected primes occur exactly once in \(L\), since they are at most \(n\) but their squares exceed \(n\).

Put \(P=\prod p_i,\ Q=\prod q_j,\ X=Q/P\). Use
\[
 m=(N/Q)Pt,\qquad (1-d/n)X\le t<X
\]
for every integer \(t\) not divisible by any member of \(S\). These give distinct integers of the required size and valuations. On a half-open interval of length \(H\), the count of multiples of a positive integer \(r\) differs from \(H/r\) by less than one, by subtracting ceilings. Inclusion-exclusion thus gives at least
\(H\prod_{s\in S}(1-1/s)-2^h\) choices. The \(k\)-th smallest protected prime is at least \(k+1\), so the product is at least \(1/(h+1)\) by telescoping. Now \(H=dX/n\) and \(X\ge x^{2v-u}/R^E\).

Finally \(F(z)=\sigma(z)/z=\sum_{r\mid z}1/r\) is nondecreasing under divisibility and factors into geometric sums over prime powers by unique factorization. Consequently
\[
 \frac{F(m)}{F(N)}
 \ge\frac{F((N/Q)P)}{F(N)}
 =\prod_i\left(1+\frac1{p_i(p_i+1)}\right)
   \prod_j\left(1-\frac1{q_j+1}\right).
\]
The first product is at least \(1+A/n\) by expansion and \(1+1/p_i\le1+1/T\). Multiplying the second product by \(1-d/n\) gives strictly more than \(1-(B+d)/n\), by \(\prod(1-z)\ge1-\sum z\) for factors with \(0\le z\le1\) (induct by multiplication), and \(1/(q_j+1)<R^{b_j}/n\). Hence \(\sigma(m)/\sigma(N)>(1+A/n)(1-(B+d)/n)=1+D/n\), as claimed.

### Constants

Use \(T=9968,\ R=101/100,\ K=7,\ d=1/2\), and
\(a_i=h/7+\lceil i/7\rceil,\ b_j=h/7+\lceil j/7\rceil\).
The following rational bounds suffice:
\[
\begin{array}{c|rr|rr|r|rr|r}
 h&u&v&a_u&b_v&E&A>&B<&R^E<\\\hline
 7&168&91&25&14&2996&129.6&98.61&10^{13}\\
 70&112&63&26&19&3017&77.81&73.17&12\cdot10^{12}
\end{array}
\]
For explicit ways to verify the table, sum each geometric progression as
\(7z^{1+h/7}(1-z^l)/(1-z)\) with \((z,l)=(R^{-2},u/7),(R,v/7)\) respectively, dividing the first by \(1+1/T\); the last column compares \(101^E\) to the stated bound times \(100^E\). Also \(R^{45}<2\). Thus \(A\le168,\ B<99\) and \(A(B+d)/n<0.001\), giving the claimed gains. Since \(2v-u=14\), the count is at least
\[
 n^6/(2\cdot71\cdot12\cdot10^{12})-2^{70}>n^4
\]
by \(n>9\cdot10^7\).

### Growing protection and gain

In fact, for \(x=\sqrt n\ge e^{20}\), put
\(h=\lfloor x/(120\log x)\rfloor\) (natural logs). For **any** \(h\) or fewer protected primes, one gets \(c=h\) and at least \(n^{h/2}\) witnesses in the same half-open neighborhood.

We use the unconditional Theorem 4.2 of P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, doi:10.1007/s11139-016-9839-4, row \(k=2,\eta_k=0.2,x_k=3594641\):
\[
 |\vartheta(y)-y|<0.2y/\log^2 y\quad(y\ge3594641),\qquad
 \vartheta(y)=\sum_{p\le y}\log p .
\]
For every \(y\ge x\), the relative error is at most \(1/2000\). Thus
\(\vartheta(1.1y)-\vartheta(y)>0.098y\), and since \(\log(1.1y)\le1.01\log y\), the interval contains more than \(y/(12\log y)\ge10h\) primes. Here \(y/\log y\) increases for \(y>e\), and \(h\ge10\) already at the threshold (use \(e>5/2\)).

Use the theorem with \(T=x,R=1.1,K=10h,\ u=8h,v=5h\), all indices \(a_i,b_j\) equal to one and \(d=1/2\). We have \(6.6h<A\le8h,\ B=5.5h\), and \(A(B+d)/n\le48h^2/n<0.01\); thus \(D>h\). As \(1.1^{13}<4\), the count exceeds
\(n^{h-1}/(2(h+1)4^h)-2^h\).
This exceeds \(n^{h/2}\): indeed \(n^{h/2-1}\ge n^{h/4}>32^h\ge4(h+1)4^h\), and \(2^h<n^{h/2}\).
