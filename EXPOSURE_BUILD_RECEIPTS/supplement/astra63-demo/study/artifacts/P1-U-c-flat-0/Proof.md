# Stability of the shifted prime-count inequality

Put \(t=\log x,\ z=1/t,\ u=1/(t-1)\), and
\(P(q)=1+q+2q^2+6q^3+24q^4\), so \(S(x)=xzP(z)\).
Use the given unconditional input, for every real \(x\ge e^{3400}\):
\[
 -166xz^6<\pi(x)-S(x)<406xz^6.
\]
Here \(\pi\) counts primes up to and including its argument. The input is
granted directly (its stated source is Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*,
arXiv:2206.12557v2, (3), followed by integration by parts).

## Transfer theorem

Let \(A>0,\ a,b\ge0\). For any nonnegative real function \(f\) on the
positive reals satisfying, for every \(x\ge e^A\),
\[
 S(x)-(166+a)xz^6<f(x)<S(x)+(406+b)xz^6,
\]
define
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right).
\]
Thus at \(A=3400\) one may take any \(-axz^6\le f(x)-\pi(x)\le bxz^6\).
Put \(U=1/A,\ Z=1/(A+1)\) and
\[
 B_{a,b}(u,z)=\frac{N(u)}{(1+u)^6}-a u(1+u)^5
 -b z(2P(z)+(812+b)z^5),
\]
where \(N\) has coefficients, constant term first,
\[
 (1,-838,-5628,-18410,-42520,-84920,-256828,
 -67660,-50467,-26002,-8860,-1802,-166).
\]
If \(C=B_{a,b}(U,Z)\ge0\), then
**\(Y_f(x)>C\) for every real \(x\ge e^{A+1}\)**.

Indeed write \(F(x)=t f(x)/x\). Then
\[
 Y_f(x)=z^{-4}((1+u)F(x/e)-F(x)^2)
 > z^{-4}\left[(1+u)(P(u)-(166+a)u^5)
 -(P(z)+(406+b)z^5)^2\right]=B_{a,b}(u,z).
\]
The shifted argument lies in range even at equality, and squaring used
nonnegativity. For the identity use \(z=u/(1+u)\); at \(a=b=0\)
the numerator after clearing factors is
\[
 u^4N(u)=(1+u)^{11}(P(u)-166u^5)
 -\left[\sum_{j=0}^4 j!u^j(1+u)^{5-j}+406u^5\right]^2 .
\]
The other terms follow by subtraction. Since \(0<u\le U,\ 0<z\le Z\),
\(N(u)\ge N(U)\ge0\) (the latter sign follows from \(C\ge0\)).
The denominator decreases when moving from \(U\) to \(u\), and both
subtracted costs are nondecreasing in their respective variables.
This proves the claim.

The test \(C\ge c\) for a nonnegative target \(c\) is also necessary
to guarantee \(Y_f>c\) from this open band alone. If \(C<c\),
at \(x=e^{A+1}\) take \(f(x)\) approaching the upper edge from within
and \(f(x/e)\) approaching the larger of zero and the lower edge
from above. If the shifted lower edge is nonnegative the limit is
\(C\); otherwise it is strictly negative. These choices are possible
since the upper edge is positive and exceeds the lower; put \(f=S\)
elsewhere above the cutoff and zero below. This necessity concerns
the band, not the smaller class around the actual primes.

## Exact numerical tests

At \(A=3400,\ a=b=r\), the following pairs of integers enclose
\(10^6 C\) strictly:
\[
\begin{array}{r|rr}
r&\text{lower}&\text{upper}\\\hline
0&751714&751715\\
550&266182&266183\\
624&200856&200857\\
625&199973&199974
\end{array}
\]
For reproducible integer arithmetic, put
\(D(s)=s^5+s^4+2s^3+6s^2+24s,\ h=3400,\ k=h+1\).
Each row is obtained by integer division (floor) of
\[
 10^6[k^{11}(D(h)-166-r)-h^6(D(k)+406+r)^2]
 \quad\text{by}\quad h^6 k^6
\]
with nonzero remainder. Thus the requested margin exceeds \(0.266182\),
and even budget 624 works for \(1/5\); 625 fails the band-only test.

## Further consequence: critical growing errors around the actual primes

Consider instead \(|f(x)-\pi(x)|\le r(t)x/t^6\) for \(t\ge3400\),
where \(r(t)=\max(0,\lambda t+d)\), \(\lambda>0,\ d\in\mathbb R\).
Uniform eventual strict positivity of \(Y_f\) holds exactly when
\[
 \lambda<1/3\quad\text{or}\quad
 \lambda=1/3,\quad d\le35/9.
\]
At equality in both parameters the pointwise worst margin is
asymptotic to \((968/9)t^{-2}\).

Indeed the unconditional estimate (3) of the same paper gives for
\(x\ge2\) an error from \(\int_2^x ds/\log s\) at most
\(9.2211x\sqrt t\,e^{-0.8476\sqrt t}=O(x/t^8)\).
Thus \(G(x)=t\pi(x)/x=\sum_{j=0}^6 j!z^j+O(z^7)\):
differentiating \(x\sum_{j=0}^6 j!z^{j+1}\) leaves a discrepancy
\(7!z^8\) from the integrand, whose integral is \(O(x/t^8)\) by
splitting at \(\sqrt x\). For degrees \(n=4,5,6\) the coefficients of
\((1+u)G(x/e)\) are \(\sum_{j=0}^n\binom nj j!=65,326,1957\)
respectively, by \(u=z/(1-z)\); those of \(G(x)^2\) are
\(64,312,1812\). Lower coefficients agree. Hence
\(Y_\pi=1+14z+145z^2+O(z^3)\).

For large \(t\) the lowest possible value at this point is attained by
opposite extreme errors as before (the lower value remains positive
since \(G\to1\)). It equals
\[
 Y_\pi-\lambda(1-z)^{-5}-d z(1-z)^{-6}
 -2(\lambda+d z)G(x)-z^4(\lambda+d z)^2
 =1-3\lambda+(14-7\lambda-3d)z+(145-19\lambda-8d)z^2+O(z^3).
\]
Its first nonzero coefficient gives the assertion, including the
positive quadratic coefficient at double equality. In the negative
cases a single counterexample uses these two extreme errors at
\(t=3n,3n-1\) respectively (positive at \(3n\), negative at \(3n-1\))
for all sufficiently large integers \(n\), and equals \(\pi\) elsewhere.
