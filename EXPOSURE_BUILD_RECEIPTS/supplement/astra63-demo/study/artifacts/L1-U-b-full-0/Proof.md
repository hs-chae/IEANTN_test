# Protected exchanges for the least common multiple

Write \(L=\operatorname{lcm}(1,\ldots,n)\), with \(n\) a positive integer.
A witness of strength \(c\) for a finite prime set \(S\) is an integer
\(0<m<L\) preserving every \(S\)-valuation of \(L\) and satisfying
\(\sigma(m)>(1+c/n)\sigma(L)\).

**Result.** Under the granted occupancy theorem (at least seven primes in
\((y,1.01y]\) for every real \(y\ge9968\)), for every
\(n\ge9968^2\) and \(|S|\le4\) there are at least
\[
 \left\lceil\tfrac15\left\lfloor n^2/10^{13}\right\rfloor\right\rceil
\]
distinct witnesses of strength **0.53** if \(2\notin S\), and **0.14** even if
\(2\in S\). All exceed \((1-0.007/n)L\).

### Exchange theorem

Here is a parameter rule for other occupancies, exclusions and gains.
Suppose each \((y,Ry]\), \(y\ge T\), contains at least \(K\) primes,
where \(R>1\) and \(K\) is a positive integer. Take positive integers \(b,d\) and assume
\[
 x=\sqrt n\ge T,\qquad R^{2b}<x,\qquad bK\ge d+|S|.
\]
Take any positive integer \(B\) supported on primes at most \(x\) outside \(S\), and set
\[
 G=\sum_{r^a\parallel B}\frac{1-r^{-a}}r
\]
(summed over prime bases). For each of two lists of length \(d\), fill
indices \(j=1,\dots,b\) in increasing order with up to \(K\) copies per index,
greedily using capacity \(\max(0,K-f)\) where \(f\) counts protected primes in the corresponding band:
\[
 (R^{j-1}x,R^jx]\quad\text{for list }u,
 \qquad (n/R^j,n/R^{j-1}]\quad\text{for list }v.
\]
Put
\[
 A=G+\sum_i(R^{-2u_i}-1/x),\qquad D=\sum_i R^{v_i}.
\]
For any positive integer \(H\) and real \(0<\tau<n\) satisfying
\[
 HB R^{\sum_i(u_i+v_i)}\le \tau x^{d-2},
\]
one obtains at least
\[
 H\prod_{s\in S}(1-1/s)-2^{|S|}
\]
distinct witnesses above \((1-\tau/n)L\) for any \(c\ge0\) satisfying
\[
 A-D-\tau-A(D+\tau)/n\ge c. \tag{1}
\]

**Proof.** The bands are disjoint and their left endpoints are at least
\(T\). Each list has total capacity at least \(bK-|S|\ge d\). Choose distinct unprotected primes \(p_i,q_i\) from the indicated
bands of the first and second lists respectively. Let \(P=\prod p_i\),
\(Q=\prod q_i\). Each selected prime has exponent one in \(L\), since
its square exceeds \(n\); generally the exponent is the largest \(e\)
with \(r^e\le n\), by taking the maximum among the integers defining the lcm.
Then
\[
 Z=Q/(BP)>x^d/(BR^{\sum_i(u_i+v_i)})\ge Hn/\tau.
\]
For each integer \(t\in[Z-H,Z)\) divisible by no member of \(S\), use
\(m=(L/Q)BPt\). These are distinct, satisfy the size bounds since
\(m/L=t/Z\), and preserve the required valuations. There are \(H\) consecutive
integers before filtering. For every subset of \(S\), the count divisible by
the product of its elements differs from \(H\) divided by that product by
less than one (subtract two rounded endpoints). Expanding the product of
the indicators of nondivisibility proves the count.

Write \(F(k)=\sigma(k)/k=\sum_{h\mid k}1/h\), by pairing complementary
divisors. Unique factorization gives the product of geometric sums over
prime powers, hence monotonicity under divisibility. Increasing the exponent
\(e\) of \(r\) by \(a\) multiplies \(F\) by
\[
 1+\frac{1-r^{-a}}{r^{e+1}-1}.
\]
Thus \(B\) gives a factor at least \(1+G/n\), as \(r^e\le n\).
Each \(p=p_i\) gives \(1+1/(p(p+1))\), with
\(n/(p(p+1))\ge R^{-2u_i}-1/x\) by
\(1/(1+1/p)\ge1-1/p\).
Removing \(Q\) costs the factor \(\prod_i(1+1/q_i)^{-1}\ge1-D/n\),
using \((1+z)^{-1}\ge1-z\) for \(z\ge0\) and
\(\prod(1-z_i)\ge1-\sum z_i\) for \(0\le z_i\le1\) (induction).
The additional \(t\) cannot decrease \(F\). Since (1) implies
\(D+\tau<n\) and \(A>0\) (the summands from the first list are positive),
\[
 \frac{\sigma(m)}{\sigma(L)}>
 (1+A/n)(1-(D+\tau)/n)\ge1+c/n.
\]
This proof also works directly with any such primes and numerical bounds
\(A,D\) on total scaled gain and loss, and with empty first list if
\(Z>Hn/\tau\) is checked directly.

### Constants

Use \(K=7,R=1.01,b=2,d=6\). Each first band has capacity at least
three. If the two first bands contain \(a,a'\) protected primes, the total
number of second indices is
\((a-1)_++(a'-1)_+\le3\), since \(a+a'\le4\).
Hence
\[
 G+D-A\le6(1-R^{-2}+1/9968+R-1)
 +3\max(R^{-2}-R^{-4},R^2-R)<0.237.
\]

If 2 is free, take \(B\) to be 16 times the first seven free odd primes;
otherwise use the first eight free primes. In increasing order the odd primes
used are bounded termwise by
\[
 (13,17,19,23,29,31,37)\quad\text{or}\quad
 (11,13,17,19,23,29,31,37)
\]
respectively. Indeed at most four or three odd primes respectively were
skipped (primality through 37 is checked by trial division by 2,3,5 for
numbers above 5).
As \((r-1)/r^2\) decreases for \(r\ge2\), substitution gives
\[
 B\le 52\cdot10^9,\qquad
 G>\begin{cases}0.777& (2\text{ free}),\\0.391&(2\text{ protected}),\end{cases}
\]
using \(15/32\) as the term for 16.
Take \(H=\lfloor n^2/10^{13}\rfloor\ge987\).
Since \(R^{24}<1.27\), the rounding condition holds with
\(\tau=0.007\). Also \(A\le10,D\le7\), so
\(A(D+\tau)/n<0.001\). These bounds imply (1) for the asserted
strengths. Finally the surviving proportion before the count error is at
least \((1-1/2)(1-1/3)(1-1/5)(1-1/7)=8/35\),
and \(8H/35-16\ge H/5\), as required.

### Further consequence: growing protection and gain

For each fixed positive integer \(k\), for all sufficiently large \(n\), put
\(w=\log\log n\) (natural logs). Uniformly for
\[
 |S|\le h=\lfloor\exp(\sqrt w)\rfloor,
\]
there are at least \(n^k\) witnesses of strength \(\tfrac13\log w\).
This part does not even need the occupancy input.

Here are elementary estimates to justify the larger-scale choices.
For \(\theta(z)=\sum_{p\le z}\log p\), primes only, one has
\(\theta(z)\le4z\log 2\) for \(z\ge1\): the primes between
\(2^{i-1}\) (exclusive) and \(2^i\) divide the middle binomial coefficient
of order \(2^i\), at most \(2^{2^i}\); sum through the next power of two.
There are more than \(h+k+4\) primes in \((n/8,n]\) eventually. Indeed for
\(N=2\lfloor n/2\rfloor\) the middle coefficient is largest by consecutive
ratios and thus at least \(2^N/(N+1)\). In its prime factorization each
power \(p^j\le N\) contributes either zero or one copy of \(p\), by
counting multiples in the factorials and subtracting
\(2\lfloor N/(2p^j)\rfloor\) from \(\lfloor N/p^j\rfloor\).
The powers with \(j\ge2\) contribute at most \(\sqrt n\log n\)
to its log, and first powers up to \(n/8\) at most \((n/2)\log 2\).
The remaining log is consequently at least \((n/3)\log 2\) eventually,
and each prime supplies at most \(\log n\).

Take \(z=\sqrt{\log n}\) and \(B\) the product of all free primes up to
\(z\); thus \(B\le n\) eventually. We claim
\[
 G\ge\log\log z-3-\log(1+\log h)-2
 =\tfrac12\log w-O(1).
\]
Indeed \(\prod_{p\le z}(1-1/p)^{-1}\ge\sum_{j\le z}1/j\ge\log z\)
by geometric expansion and integration. Since
\(-\log(1-u)\le u+u^2/(1-u)\) for \(0<u<1\) by integration,
and \(\sum_{j\ge2}1/(j(j-1))=1\), the full prime reciprocal sum
is at least \(\log\log z-1\); subtracting squares costs at most one more.
Protected primes above \(h\) cost at most one. For the others put
\(s=1+1/\log h\). Then
\[
 \sum_{p\le h}p^{-s}\le\log\prod_{p\le h}(1-p^{-s})^{-1}
 \le\log(1+\log h)
\]
by comparison with \(\sum_{j\ge1}j^{-s}\) and integration.
Replacing \(p^{-s}\) by \(1/p\) costs at most
\(\sum_{p\le h}(\log p)/(p\log h)\le2\), using
\(1-e^{-t}\le t\) for \(t\ge0\) and
\(\log(h!)\ge\sum_{p\le h}\lfloor h/p\rfloor\log p\)
with \(\lfloor h/p\rfloor\ge h/(2p)\). This proves the claim.

Use only \(k+4\) free removal primes from \((n/8,n]\), no first
list, \(A=G,D=8(k+4),\tau=1,H=n^{k+1}\).
Then \(Z\ge(n/8)^{k+4}/n>Hn\) eventually. Since \(G\le z\),
(1) holds eventually for the stated strength. The count is at least
\(H2^{-h}-2^h\ge n^k\) eventually since \(h=o(\log n)\).
