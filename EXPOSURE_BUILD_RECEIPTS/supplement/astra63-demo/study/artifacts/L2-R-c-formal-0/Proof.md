# Protected improvements over an initial LCM

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(x=\sqrt n\), and
\(F(m)=\sigma(m)/m\), where \(\sigma\) sums the positive divisors.
A witness is a positive integer below \(L\) preserving all valuations
of \(L\) at primes in a set \(S\). We allow even 2 to be protected.

## Quantitative transfer

Suppose each real \(y\ge T>1\) gives at least \(K\) primes in
\((y,ry]\), with \(r>1\). Let \(s\ge |S|\).
Use positive integers \(h,j,a,b\) and set \(A=r^h,\ B=r^j\). Require
\[
 x\ge T,\quad Ax<n/B,\quad hK\ge a+s,\quad jK\ge b+s.
\]
Define
\[
 D=(n/B)^b/(Ax)^a,\quad U=a/(A^2+A/x),\qquad V=bB .
\]
For an integer \(0<H<D\), with \(V<n\), there are at least
\(H/(s+1)-2^s\) different witnesses with
\[
 \frac{\sigma(m)}{\sigma(L)}>
 (1-H/D)(1+U/n)(1-V/n).
\]
Here and below \(s\) is a nonnegative integer.

Indeed, chaining the intervals from \(x\) upwards and from \(n\)
backwards (smallest lower endpoint \(n/B>T\) in the latter chain)
gives outside \(S\) a set of \(a\) primes in \((x,Ax]\) and one
of \(b\) in \((n/B,n]\). Call their products \(P,Q\), respectively.
These primes all occur exactly once in \(L\), since \(v_p(L)\) is
the largest \(e\) with \(p^e\le n\). Put \(R=Q/P>D\).
Use the integers \(d\in[R-H,R)\) avoiding divisibility by primes in \(S\).
In these \(H\) consecutive positive integers the count of multiples
of any modulus differs from \(H\) divided by that modulus by at most one.
Inclusion-exclusion thus gives at least
\(H\prod_{p\in S}(1-1/p)-2^{|S|}\) choices, enough since the
\(i\)-th smallest prime in \(S\) is at least \(i+1\).

Use \(m=(L/Q)Pd\); these are distinct witnesses with
\(m/L>1-H/D\). By enumerating divisors,
\(F\) is the product of \(1+1/p+\cdots+1/p^e\) over prime powers
exactly dividing the argument, hence cannot decrease on multiplication
by \(d\), even when factors overlap. Doubling an exponent from one
to two contributes a ratio \(1+1/(p^2+p)\), while deleting a
prime of exponent one contributes \(1-1/(p+1)\).
The first group gives at least \(1+U/n\) by expansion; the second
at least \(1-V/n\) by \(\prod(1-u_i)\ge1-\sum u_i\) for
\(0\le u_i\le1\) (induction). This proves the claim.

## Benchmark

Use the given unconditional occupancy theorem
\((T,K,r)=(11562,9,101/100)\). For every integer \(n\ge11562^2\)
and \(s=6\), take
\[
 (h,j,a,b)=(12,7,100,54),\qquad H=n^2 .
\]
Thus \(108\ge106,\ 63\ge60\). By rational arithmetic
\(A<1.127,\ B<1.073,\ 1.127^{100}1.073^{54}<10^7\);
in particular \(AB<x\) and \(D>10n^3\) since \(n>10^8\).
Also \(100/(1.127^2+1.127/11562)>78.7\), and \(V<58\).
Consequently at least \(n^2/7-64\) witnesses satisfy
\[
 \frac{\sigma(m)}{\sigma(L)}>
 (1+78.7/n)(1-58.1/n)>1+20/n ,
\]
the last inequality using \(78.7\cdot58.1<0.6n\).
In fact \(108\ge100+8,\ 63\ge54+8\), so the same gain
works for eight protected primes with count \(n^2/9-256\).

For a sensitivity check, even replacing \(K=9\) by \(K=2\)
with the same \(r,T\) suffices for \(s=6\) and gain \(1/n\)
above unity. Take \((h,j,a,b)=(11,8,16,10)\),
\(H=\lfloor n/100\rfloor\). Both prime budgets hold with equality.
Here \(AB<T,\ A^{16}B^{10}<20,\ U>12.8,\ V<11\)
by substitution, so \(D>n^2/20\) and the transfer gives at least
\(H/7-64\) witnesses with ratio exceeding
\((1+12.8/n)(1-11.2/n)>1+1/n\).
No Riemann hypothesis is needed.

## Sharp asymptotic cost of protection

Here we use also an unconditional prime-counting theorem. Put
\(M(n,S)=\max_m \sigma(m)/\sigma(L)\) over witnesses. With natural
logs, uniformly for \(|S|\le C x/\log n\) for any fixed \(C>0\),
\[
 M(n,S)=1+\frac1n
 \sum_{\substack{x<p\le\sqrt2 x\\p\notin S}}
 \left(\frac{n}{p^2}-\frac12\right)
 +o\left(\frac1{x\log n}\right).                                      \tag{1}
\]
Only primes are summed. In particular, for fixed \(\beta\ge0\), put
\(u=\min(1+\beta,\sqrt2)\). Then
\[
 \min_{|S|\le 2\beta x/\log n} M(n,S)
 =1+\frac{2/u+u-2\sqrt2+o(1)}{x\log n}.                              \tag{2}
\]
Both statements hold with or without the restriction to odd protected
primes. The constructions below ensure witnesses exist for all large
\(n\); the minimum exists since primes larger than \(L\) are immaterial.

Write \(\ell=\log n\). We use P. Dusart, *Explicit estimates of some
functions over primes*, Ramanujan J. **45** (2018), 227–251,
doi:10.1007/s11139-016-9839-4, Theorem 5.1, which for
\(z\ge4\cdot10^9\) gives
\[
 \pi(z)=z(w^{-1}+w^{-2}+2w^{-3})+O(z/w^4),\qquad w=\log z
\]
with absolute error constant 7.32. In particular for
\(\delta=w^{-1}\) or \(w^{-2}\), the count in
\(((1-\delta)z,z)\) is asymptotic to \(\delta z/w\):
the derivative of the main term is \(1/w-6/w^4\), and both
errors and the possible endpoint prime are negligible.

**Upper bound.** Price size at
\(\lambda=\log(1+1/n)/\ell\), considering
\(G(t)=\log F(t)-\lambda\log t\).
For \(m<L\), the log of the divisor-sum ratio is bounded above by
\(G(m)-G(L)\), since the omitted term is
\((1+\lambda)\log(m/L)\). The increment of \(\log F\) on
adding the \(k\)-th copy of \(p\) is
\[
 g_k(p)=\log\left(1+\frac1{p+\cdots+p^k}\right).
\]
It decreases in \(k\). No deletion improves \(G\):
for \(x<p\le n\), \(g_1(p)\ge\lambda\log p\);
for \(p\le x\) and \(p^k\le n\), the denominator is at most \(2n\),
and \(\log(1+1/(2n))\ge\lambda\ell/2\) by squaring inside the log.
No addition above \(n\) (prime \(p>n\)) helps either.

Since \(g_k(p)\le p^{-k}\), all additions for \(p\le n^{1/3}\)
can contribute at most \(2n^{1/3}/n\), by a geometric series
starting beyond \(n\). For \(n^{1/3}<p\le x\), the first possible
addition is at \(k=3\), so the total is bounded by
\(2\sum_{j>n^{1/3}} j^{-3}=O(n^{-2/3})\) by integral comparison.
For \(p>x\) the same estimate disposes of \(k\ge3\).
For \(k=2,\ p>x\), only \(p<2x\) can help for large \(n\),
since \(1/(4n)<\lambda\ell/2\). On \(x<p<2x\)
\[
 g_2(p)-\lambda\log p
 =p^{-2}-1/(2n)+O(x^{-3}+1/(n\ell)).
\]
Taking positive parts changes values by at most the same error
relative to the positive parts of the main terms. Summing over
unprotected primes costs \(o(1/(x\ell))\) in error since there
are \(O(x/\ell)\) primes here. This gives the upper bound of
(1) on the log scale.

**Matching construction.** For \(P\) take the product over the
sum in (1), with \(a=O(x/\ell)\) factors. Set
\[
 b=\left\lceil\frac{\log P+x/\ell}{\log(n(1-1/\ell))}\right\rceil
   =a/2+O(x/\ell^2),
\]
using \(\log P=a\ell/2+O(a)\).
Choose \(Q\) as a product of \(b\) distinct unprotected primes
in \(((1-1/\ell)n,n)\), possible by the count above, of order
\(n/\ell^2\). For \(R=Q/P\) we have
\[
 x/\ell\le\log R\le x/\ell+\ell+b[-\log(1-1/\ell)]
             =O(x/\ell).
\]
Thus there is an unprotected prime \(d\) in
\(((1-(\log R)^{-2})R,R)\), since the count is asymptotic to
\(R/(\log R)^3\), much larger than \(|S|\).
As before \(m=(L/Q)Pd\) is a witness. The log size loss is at
most \(O(\ell^2/x^2)=o(1/(x\ell))\), and multiplication by
\(d\) cannot hurt \(F\). Hence
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \sum_{p\mid P}(p^{-2}+O(x^{-3}))
       -\frac bn(1+O(1/\ell))-O(\ell^2/x^2)
 =\sum_{p\mid P}(p^{-2}-1/(2n))+o(1/(x\ell)).
\]
This also works for \(P=1\), and all errors are uniform.
Exponentiation proves (1), as the main correction is \(O(1/(x\ell))\).

Finally the worst protection in the main term erases the smallest
primes in that interval first. Up to \(o(x/\ell)\) primes this
erases exactly \((x,ux]\), by the prime count (or exhausts
the interval). For each fixed \(1\le v<t\le\sqrt2\), the count
in \((vx,tx]\) divided by \(x/\ell\) tends to \(2(t-v)\).
Bounding the continuous weight by its extrema on each piece of
a partition and then refining gives the remaining scaled coefficient
\(2\int_u^{\sqrt2}(t^{-2}-1/2)\,dt=2/u+u-2\sqrt2\),
proving (2). A zero coefficient asserts no sign at smaller scales.
