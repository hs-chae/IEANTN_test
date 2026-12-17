# Surplus in the divisor sum below a least common multiple

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(\sigma(h)=\sum_{d\mid h}d\) (positive divisors), and call a positive integer admissible if it is below \(L\) and has the same prime exponents as \(L\) on a prescribed prime set \(S\). We allow even 2 in this set. All results here are unconditional.

**Conclusion.** For every integer \(n\ge9968^2\) and \(|S|\le4\), more than \(n^4/40\) distinct admissible integers satisfy
\[
 \sigma(m)>(1+31/n)\sigma(L).
\]
In fact they can all be taken in \([(1-1/(2n))L,L)\).

## Transfer theorem

Suppose every real \(y\ge T>1\) has at least \(K\ge1\) primes in \((y,ry]\), with \(r>1\). Take integer \(n\ge T^2\), \(|S|\le s\), and positive integer counts \(a,b\), with \(K,s\) integers. Put \(x=\sqrt n\),
\[
 h_i=\lceil(i+s)/K\rceil,\quad H_j=\sum_{i=1}^j h_i,\quad
 A=\sum_{i=1}^a r^{-2h_i},\qquad B=\sum_{i=1}^b r^{h_i}.
\]
Require \(x r^{h_a}<n r^{-h_b}\). For any \(0<d<n\), put
\[
 C=\frac{A}{1+1/x+1/n}-B-\frac{d}{1-d/n},\qquad
 M=2^{-s}d\, n^{b-a/2-1}r^{-H_a-H_b}-2^s.
\]
There are at least \(M\) admissible integers in \([(1-d/n)L,L)\) giving \(\sigma(m)/\sigma(L)>1+C/n\).

Indeed, take the first \(a\) primes \(p_i>x\) outside \(S\) in increasing order, and the first \(b\) primes \(q_i\le n\) outside \(S\) in decreasing order. Stacking the given half-open intervals upwards from \(x\) and downwards from \(n\) gives
\[
 p_i\le xr^{h_i},\qquad q_i>nr^{-h_i}
\]
in the respective ranges: \(Kh_i-s\ge i\), and even the smallest lower endpoint on the descending side exceeds \(x\). All chosen primes are distinct with exponent one in \(L\), since they lie in \((x,n]\).

Set \(P=\prod p_i, Q=\prod q_i, D=Q/P\), and \(U=LP/Q\). Thus \(D\ge n^{b-a/2}r^{-H_a-H_b}\). For each integer \(t\) in
\[
 [(1-d/n)D,D)
\]
not divisible by any member of \(S\), take \(m=tU\). These are distinct and admissible. In any such interval of length \(w\) the count is at least \(w2^{-s}-2^s\): expand the product of indicators of nondivisibility by inclusion-exclusion, counting multiples of each product \(e\) with error at most one from \(w/e\); the density \(\prod_{p\in S}(1-1/p)\) is at least \(2^{-s}\). This proves the count.

Crucially \(F(h)=\sigma(h)/h=\sum_{e\mid h}1/e\) cannot decrease on multiplication, even with common factors. By unique factorization this sum factors into geometric sums over primes. Thus
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(1-d/n)+\sum_i\log(1+1/(p_i^2+p_i))
       -\sum_i\log(1+1/q_i).
\]
Using \(u/(1+u)\le\log(1+u)\le u\) for \(u>-1\) (by integration), and \(p_i^2+p_i+1\le nr^{2h_i}(1+1/x+1/n)\), this is strictly greater than \(C/n\). This suffices by \(e^v\ge1+v\).

## Specialization

Use the granted occupancy statement for \((T,K,r)=(9968,7,101/100)\). Take \(s=4,a=150,b=82,d=1/2\). The final indices are 22 and 13; \(r^{35}<2\) gives separation. Here are rational arithmetic details:
\[
 A=7\sum_{j=1}^{22}r^{-2j}-4r^{-2}>119.55,\quad
 B=7\sum_{j=1}^{12}r^j+2r^{13}-4r<88,
 \qquad H_a+H_b=2335<2400.
\]
These bounds follow by summing the geometric series (equivalently multiply through by \(100\cdot101^{44}\) and \(100^{13}\), respectively). Now \(1+1/x+1/n<1.0002\), \(d/(1-d/n)<0.501\), so \(C>31\). Also \(r^{2400}<(3)^{24}<n^2\), using \((1+1/100)^{100}<3\) by binomial expansion and \(j!\ge2^{j-1}\) for \(j\ge1\). Hence \(M>n^4/32-16>n^4/40\).

## Sharp asymptotic effect of protection

Let \(R(n,S)\) be the maximum of \(\sigma(m)/\sigma(L)\) over admissible integers, and put \(N=\sqrt n/\log n\). Uniformly for \(|S|\le c_0 N\) with any fixed \(c_0\ge0\), as \(n\to\infty\),
\[
 n(R(n,S)-1)=\sum_{x<p\le\sqrt2 x,\ p\notin S}
 \left(\frac n{p^2}-\frac12\right)+o(N).                 \tag{1}
\]
In particular, for fixed \(\alpha\ge0\) and \(u=\min(1+\alpha/2,\sqrt2)\),
\[
 \lim_{n\to\infty}\sqrt n\log n\,
 \min_{|S|\le\alpha N}(R(n,S)-1)
 =2\int_u^{\sqrt2}(t^{-2}-1/2)\,dt.
\]
The same limit holds restricting protection to odd primes. At fixed bounded protection the limiting coefficient is \(3-2\sqrt2\).

For the upper bound, the increase in \(\log F\) from exponent \(k-1\) to \(k\) at \(p\) is
\[
 g(p,k)=\log(1+1/(p+\cdots+p^k)).
\]
Charge \(\lambda\log p\) for this step, with \(\lambda=\log(1+1/n)/\log n\). Every step present in \(L\) has nonnegative net value for large \(n\): at \(k=1\) this is immediate; at \(k\ge2\), \(g\ge (1-1/p)/p^k\ge1/(2n)\) by the logarithm inequality and geometric series, and \(\log p\le(\log n)/2\). Since \(m<L\), the log divisor-sum ratio is at most the increase in \(\log F\), and the increase in \(\log F\) is bounded above by that in \(\log F(h)-\lambda\log h\). Thus we need count only positive net values of absent steps outside \(S\).

Absent first steps have negative net value. For absent steps \(k\ge3\), even the gross values sum to \(O(n^{-2/3})\): for each \(p\le n^{1/3}\) sum \(p^{-k}\) from the first absent power to get at most \(2/n\), and for larger primes sum \(2p^{-3}\) over all integers above \(n^{1/3}\). For absent second steps \(p>x\), those with \(p>2x\) have negative net value for large \(n\); up to \(2x\),
\[
 n(g(p,2)-\lambda\log p)=n/p^2-1/2+O(1/\log n)
\]
uniformly by the same log bounds. There are \(O(N)\) primes here by the prime number theorem, for which we use P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Theorem 5.1 (its asymptotic formula for \(\pi(z)\) for \(z\ge4\cdot10^9\) implies \(\pi(z)\sim z/\log z\)). Taking positive parts gives the asserted upper bound for \(n\log R\).

For the reverse bound take all primes in (1) as the added primes, of count \(a=O(N)\). Fix \(0<\epsilon<1/2\). Use the least nonnegative integer \(b\) satisfying
\[
 ((1-\epsilon)n)^b\ge(\sqrt2 x)^a\,2n\,4^{|S|}.
\]
By taking logs, \(b=a/2+O_{c_0}(N/\log n+1)\). By the same prime number theorem there are \(\sim\epsilon n/\log n\) primes in \(((1-\epsilon)n,n]\), so we may choose \(b\) such primes outside \(S\) for removal, disjoint from the additions. The preceding construction with \(d=1\) works also with empty products: \(D\ge 2n4^{|S|}\) ensures at least one choice of \(t\). Its log bound gives
\[
 n\log R\ge\sum_{p\text{ in (1)}} n/p^2-O(a/x)-b/(1-\epsilon)-O(1).
\]
This proves existence for large \(n\) and, letting \(\epsilon\downarrow0\) after taking limits on scale \(N\), proves (1) for the logarithm uniformly. Exponentiation changes the scaled expression \(n\log R\) by \(O(N^2/n)=o(N)\).

Finally the sum is minimized by protecting the smallest primes in the displayed range first, since weights decrease. For fixed \(1\le v<w\le\sqrt2\) the prime count in \((vx,wx]\) divided by \(N\) tends to \(2(w-v)\) by the same theorem. Thus removing up to \(\lfloor\alpha N\rfloor\) initial primes differs in count from cutting at \(ux\) by \(o(N)\) (stop when exhausted). The weights are bounded, and upper and lower Riemann sums on fixed partitions of the remaining interval give the stated integral on refinement.
