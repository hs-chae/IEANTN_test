# Stability under two independent errors

Use natural logarithms. Write
\[
 P_a(s)=s^{-1}+s^{-2}+2s^{-3}+6s^{-4}+24s^{-5}+as^{-6},
 \quad S(y)=yP_0(\log y).
\]
For nonnegative real functions on the positive reals put
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right),\qquad t=\log x.
\]

## Transfer theorem

Suppose for every real \(y\ge e^A\), \(A>0\), with \(s=\log y\),
\[
 P_l(s)<g(y)/y<P_h(s),\qquad
 -(p+cs)\le s^6(f(y)-g(y))/y\le q+ds,
\]
where \(p,q,c,d\ge0\). Choose \(m\le l-p,\ M\ge h+q\)
with \(m\le-206,\ M\ge0\). Define, for \(t>1, u=1/(t-1), z=1/t\),
\[
\begin{split}
 F_m(u)&=(206+m)u+(311+5m)u^2+(272+10m)u^3\\
 &\quad +(126+10m)u^4+(24+5m)u^5+mu^6,\\
 G_M(z)&=(72+2M)z+(132+2M)z^2+(288+4M)z^3\\
 &\quad +(576+12M)z^4+48Mz^5+M^2z^6,\\
 B(t)&=1+F_m(u)-G_M(z)-c(1+u)^5\\
 &\quad -2d(1+z+2z^2+6z^3+24z^4+Mz^5)-d^2z^4.
\end{split}
\]
Then **for every real** \(x\ge e^{A+1}\),
\[
 Y_f(x)> B(t)\ge B(A+1).
\]

Indeed set \(a=f(x/e)/(x/e), b=f(x)/x\).
Since \(t-1\ge A\), both estimates apply and
\[
 Y_f(x)=t^5a-t^6b^2>
 t^5 P_{m-c(t-1)}(t-1)-t^6P_{M+dt}(t)^2=B(t).
\]
Here \(0\le b<P_{M+dt}(t)\) justifies squaring. For the identity, put
\(D=t^4+2t^3+5t^2+16t\). Before the slope corrections the two terms are
\[
 (1+u)^5(u^{-4}+u^{-3}+2u^{-2}+6u^{-1}+24+mu)
 =D+65+F_m(u),
\]
\[
 (t^2+t+2+6z+24z^2+Mz^3)^2=D+64+G_M(z),
\]
by multiplication using \(t=1+1/u\) in the first. These identities hold without sign restrictions. In particular the lower sixth coefficient contributes exactly \(mu(1+u)^5\); discarding the amplification for negative \(m\) would be unsafe. All nonconstant coefficients of \(B\) in \(u,z\) are nonpositive, and both arguments decrease. This proves the assertion including the endpoint.

When \(m=l-p,M=h+q\) and \(P_{m-cA}(A)\ge0\), this bound is the exact infimum over the class allowing the centre \(g\) to vary in the bracket (assuming \(l<h\)). At \(y=e^A,e^{A+1}\) take the centre coefficients respectively \(l+\epsilon,h-\epsilon\) and saturate the lower and upper errors respectively. Elsewhere in the range use a coefficient sufficiently close to \(h\) for the centre and saturate the upper error (the resulting upper envelope is positive); outside take zero. Here the centre need only satisfy the displayed bracket; if required nonnegative assume also \(P_h(s)>0\) throughout. Let \(\epsilon\downarrow0\). No claim of sharpness for a fixed prime count follows from varying the centre.

## Benchmark

The unconditional bracket granted in the problem (attributed there to Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2, (3), followed by integration by parts) is precisely the first hypothesis with \(g=\pi\), counting primes at most the argument, \(A=4096,l=112,h=129\). Take \(c=d=0,p=q=r\), so for \(r\ge318\) we may use \(m=112-r,M=129+r\). At \(r=950\) this gives
\[
 Y_f(x)> 3/10 \qquad(x\ge e^{4097}).
\]
For an integer-arithmetic check define \(H_a(n)=n^5+n^4+2n^3+6n^2+24n+a\).
With \(n=4096,k=n+1\), the endpoint value is
\[
 \frac{k^{11}H_{112-r}(n)-n^6 H_{129+r}(k)^2}{(nk)^6}.
\]
In fact writing this fraction as \(E(r)\), direct substitution (multiply through by the positive denominator) gives
\[
\begin{array}{c|rrrrr}
 r&950&1087&1088&1360&1361\\\hline
 \lfloor 10^9 E(r)\rfloor&301034597&200651947&199919227&619367&-113353
\end{array}
\]
Thus the benchmark bound can be strengthened to **0.301034597**. By inclusion of the allowed errors the target \(1/5\) holds through budget 1087, and uniform positivity through 1360. These are the largest integer budgets for those guarantees from the bracket alone by the infimum construction (the required lower values are positive since \(n^5>1361\)).

For the actual prime count the target fails at budget 1105 and positivity fails at 1378. Indeed for either such \(r\), modify \(\pi(y)\) by \(-ry/n^6\) at \(e^n\) and by \(+ry/k^6\) at \(e^k\), nowhere else. Nonnegativity follows from the lower bracket. Applying the opposite sides of the bracket gives the strict upper bound \(E(r-17)\), i.e. \(Y_f(e^k)<E(r-17)\), since \(129-r=112-(r-17)\) and \(112+r=129+(r-17)\).

## A critical error law for the actual prime count

Allow, for all sufficiently large arguments \(y\), errors of absolute size at most
\[
 y s^{-6}(\lambda s+b),\qquad s=\log y,
\]
where \(\lambda>0\) and \(b\) is any fixed real number. Take the starting point fixed and large enough that the budget is nonnegative. Then:

* A uniform positive constant lower bound for all sufficiently large \(x\) exists exactly when \(\lambda<1/3\).
* At \(\lambda=1/3\), strict positivity for all sufficiently large \(x\) holds exactly when \(b\le35/9\). At equality the pointwise worst value is asymptotic to \(968/(9t^2)\).

Indeed the unconditional prime number theorem expansion (C. Axler, *On Ramanujan's prime counting inequality*, arXiv:2207.02486v2, (1.4), \(n=7\)) gives
\[
 \pi(y)/y=P_{120+720/s+O(s^{-2})}(s).
\]
Thus the lower perturbed value is eventually positive. At each sufficiently large \(x\) the minimum is attained by saturating negatively at \(x/e\), positively at \(x\), and leaving the function equal to \(\pi\) elsewhere. This is exactly the algebraic expression \(B(t)\) with
\[
 m=120-b+720u+O(u^2),\quad M=120+b+720z+O(z^2),\quad c=d=\lambda,
\]
without invoking monotonicity. Using \(u=z+z^2+O(z^3)\), the first two coefficients of \(F_m\) in \(z\) are \(326-b,1957-6b\), and those of \(G_M\) are \(312+2b,1812+2b\). The slope losses contribute \(\lambda(3+7z+19z^2)+O(z^3)\). Hence the minimum is
\[
 1-3\lambda+(14-3b-7\lambda)z+(145-8b-19\lambda)z^2+O(z^3).
\]
The claims follow by signs; where necessary even a single function realizes these minima along an unbounded sequence by using \(t=3j\) for all sufficiently large integers \(j\), since the pairs of arguments are disjoint. No step requires RH.
