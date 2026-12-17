# Stability of the strong Ramanujan difference

Let \(\pi(x)\) count primes at most \(x\). Use the natural logarithm. Write
\[
 P(u)=1+u+2u^2+6u^3+24u^4,\quad S(x)=xuP(u),\qquad u=1/\log x
\]
on \(x>1\). Our sole number-theoretic input is the granted prime-counting bracket (supplied as a consequence of Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2, (3), by integration by parts): for every real \(x\ge e^{3400}\),
\[
 S(x)-166xu^6<\pi(x)<S(x)+406xu^6.
\]
We take this bracket itself as given; we need no additional assertion from that paper.

**Transfer theorem.** Let \(T>1\), \(a\ge206\), \(b,c\ge0\). Suppose a nonnegative function satisfies
\[
 S(x)-x(au^6+cu^5)< f(x)< S(x)+x(bu^6+cu^5)
 \qquad(x\ge e^{T-1}).
\]
Define
\[
\begin{aligned}
 D_a(v)&=v[(a-206)+(5a-311)v+(10a-272)v^2
 +(10a-126)v^3+(5a-24)v^4+av^5],\\
 Q(u)&=72u+132u^2+288u^3+576u^4,\\
 H(u,v)&=1-D_a(v)-c(1+v)^5-Q(u)
 -2(bu+c)P(u)-(bu+c)^2u^4.
\end{aligned}
\]
Then for every real \(x\ge e^T\), setting \(t=\log x\),
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right)
 >H(1/T,1/(T-1)).
\]
For closed brackets the conclusion holds with a weak inequality.

Indeed, put \(s=t-1\), \(v=1/s\), so \(x/e=e^s\) is in range. By the lower bound there and the upper bound at \(x\) (squaring uses nonnegativity),
\[
 Y_f(x)> t^5 v P(v)-(av+c)(1+v)^5
 -t^4(P(u)+(bu+c)u^4)^2.
\]
For \(R(t)=t^4+2t^3+5t^2+16t+64\), direct expansion gives
\[
 t^5vP(v)=R(t)+1+206v+311v^2+272v^3+126v^4+24v^5,\qquad
 t^4P(u)^2=R(t)+Q(u).
\]
For the first identity expand \((s+1)^5\) against \(P(1/s)/s\); the polynomial part in \(s\) is \(s^4+6s^3+17s^2+36s+89\).
Thus the right side is exactly \(H(u,v)\). All coefficients of \(1-H\) are nonnegative, so replacing \(u,v\) by their upper endpoints proves the result. The same expansion gives equality with \(H(u,v)\) if the two indicated bracket values are taken exactly. In particular the bound is the infimum for the class of functions in this theorem if the lower endpoint at \(e^{T-1}\) is nonnegative: take the two values arbitrarily close to the indicated extremes from inside, and elsewhere in range take the midpoint between the upper bound and the maximum of zero and the lower bound. This is admissible since the upper bound is positive and the interval has positive length. This sharpness concerns the bracket, not the fixed primes.

**Applications.** For errors \(|f(x)-\pi(x)|\le x(ru^6+cu^5)\) in the given prime range, use \(a=166+r, b=406+r\) for \(r\ge40\) (smaller budgets may be enlarged). At \(T=3401\) we have, by rational substitution, the following strict enclosures for the endpoint value:
\[
\begin{array}{cc|cc}
r&c&\text{lower}&\text{upper}\\
550&0&.266182&.266183\\
624&0&.200856&.200857\\
625&0&.199973&.199974\\
550&1/50&.206141&.206142
\end{array}
\]
For example to check each row, put \(m=3400,n=m+1,k=50c\);
multiply \(H\) by \(2500m^6 n^{10}\) and compare with the same multiples of the two decimals. The lower bracket is positive at the shifted endpoint in these rows since \(P(1/m)\ge1>a/m^5+c/m^4\).
This proves the benchmark including equality of the argument with \(e^{3401}\); 624 is even the largest integer radius with \(c=0\) certifying a fifth by this combined bracket alone. Indeed at 625 the infimum just proved is below a fifth, and all larger radii contain this class. Even if one requires an abstract center in the original open prime bracket, the same examples at 625 work: take the center near the appropriate endpoints there and perturb by the full signed budget, taking both functions equal to \(S\) at all other points in range.

**Critical size of perturbations.** For fixed finite \(r,c\ge0\) the best uniform lower bound over all eligible functions and all \(x\ge e^T\) tends to \(1-3c\) as \(T\to\infty\). Indeed the transfer bound tends to that number by continuity. For the reverse direction choose one function equal to \(\pi\) except at \(x_n=e^{2n}\) and \(x_n/e\) for sufficiently large integers \(n\), adding the full allowed error at the former and subtracting it at the latter. These points are disjoint, and the result is nonnegative since \(\pi(x)/(xu)\to1\) by the bracket, whereas the relative perturbation in these units vanishes. The bracket also gives
\[
 \pi(x)/(xu)=P(u)+d(x)u^5,\qquad -166<d(x)<406.
\]
Consequently at \(x_n\) the equality expansion above applies with \(a=r-d(x_n/e), b=r+d(x_n)\), regardless of their signs. These parameters stay bounded, so \(Y_f(x_n)\to1-3c\), proving the reverse bound on every tail. Hence a positive uniform margin on some tail is possible exactly for \(c<1/3\); in that case increasing integer \(T\) from 3401 until the explicit transfer bound is positive suffices.
