# A two-point stability estimate and a critical scale

Write \(t=\log x,\ z=x/e,\ u=1/t,\ y=1/(t-1)\),
\(P(v)=1+v+2v^2+6v^3+24v^4\), and
\(S(w)=wP(1/\log w)/\log w\).
Use the granted unconditional input
\[
 112<(\pi(w)-S(w))(\log w)^6/w<129
 \qquad(w\ge e^{4096}).
\]
Here primes at the endpoint are counted. The input is taken as given, not inferred from any hypothesis on zeros.

**Transfer theorem.** Suppose \(t\ge4097\), \(m\le0,\ 0\le H\le2000\), and
\[
 f(z)\ge S(z)+mz y^6,\qquad 0\le f(x)\le S(x)+Hx u^6.
\]
Then
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(z)-f(x)^2\right)
 \ \ge\ 1+(131+501m/500-2H)u.
\]
The coefficients may be chosen separately at each pair.

Indeed put \(L=tf(z)/z,\ R=tf(x)/x\); then \(u^4Y=L-R^2\).
We have \(0<u\le y\le1/4096,\ y=u(1+y)\), so
\[
 L\ge (1+y)P(y)+m u^5(1+y)^6.
\]
Since \((4097/4096)^6\le501/500\), the last summand is at least
\(501m u^5/500\), using the negative sign. Put
\(Q(v)=1+2v+5v^2+16v^3+65v^4+206v^5\).
By multiplication,
\[
 (1+y)^5((1+y)P(y)-Q(u))
 =517y^6+583y^7+398y^8+150y^9+24y^{10}.
\]
Thus \(L\ge Q(u)+501m u^5/500\).

Also \(0\le R\le P(u)+Hu^5\). Squaring the upper bound gives
\[
 Q(u)-u^4-134u^5+
 u^5\{132u+288u^2+576u^3+H(2P(u)+Hu^5)\}.
\]
The braces are at most \(2H+3\): after subtracting \(2H\) the polynomial has nonnegative coefficients, and at \(u=1/4096,H=2000\) is less than 3 by rational substitution. Subtraction proves the claim.

**Uniform bounds.** Suppose \(f\ge0\) and
\(|f(w)-\pi(w)|\le B w/(\log w)^6\) on the entire input range. For
\(112\le B\le1871\), take \(m=112-B,H=129+B\), valid even at \(x=e^{4097}\) since \(z\ge e^{4096}\). Hence
\[
 Y_f(x)\ge 1-\frac{7388+1501B}{500\cdot4097}.
\]
Indeed the numerator divided by 500 is \(15-112/500+(3+1/500)B\).
This gives at least \(3/10\) for \(B=950\), at least \(1/5\) even for \(B=1086\), and a positive bound for \(B=1359\). Smaller budgets inherit all applicable bounds by inclusion.

**A sharp asymptotic transition.** More generally let the nonnegative budget on that range be \(B(s)\) at log argument \(s\), with
\(B(s)=cs+d\) eventually, \(c\ge0\). For each sufficiently large \(x\), let \(I(x)\) be the infimum of \(Y_f(x)\) over these admissible functions. Then
\[
 I(x)=1-3c+(14-8c-3d)u+(145-19c-8d)u^2+O(u^3).
\]
Consequently a uniform positive constant on some tail exists exactly for \(c<1/3\). At \(c=1/3\) strict positivity for every admissible function throughout some common tail holds exactly for \(d\le34/9\), including equality.

For this refinement use the unconditional estimate of Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, p. 2 (3) (Corollary 22):
\[
 |\pi(w)-\int_2^w dr/\log r|
 \le 9.2211w\sqrt{s}\exp(-0.8476\sqrt{s}),\quad s=\log w,\quad w\ge2.
\]
It implies \(\pi(w)s/w=\sum_{j=0}^6 j!s^{-j}+O(s^{-7})\):
the exponential beats each power by its series, and seven integrations by parts leave a constant and \(7!\int_2^w dr/\log^8 r=O(w/s^8)\) by splitting at \(\sqrt w\).
In particular the permitted lower endpoint is eventually positive. Since \(x,z\) are distinct, the infimum is attained by taking the lower endpoint at \(z\), the upper at \(x\), and \(\pi\) elsewhere.

For clarity, in \(L-R^2\) the unperturbed coefficients of \(u^n\) through degree six are
\(\sum_{j=0}^n\binom nj j!-\sum_{j=0}^n j!(n-j)!\), by expanding
\(u^j/(1-u)^{j+1}\) in the first term (differentiate the geometric series). These are \(0,0,0,0,1,14,145\).
After division by \(u^4\) the endpoint changes subtract
\[
 c(1-u)^{-5}+du(1-u)^{-6}
 +2(c+du)(1+u+2u^2+O(u^3))+u^4(c+du)^2.
\]
Expansion gives the asserted formula. At the double cancellation \(c=1/3,d=34/9\) the quadratic coefficient is positive. The claims follow from the first nonzero term; failures can even be witnessed along a sequence by one function, since the pairs for \(x=e^{2n}\) are disjoint and one can assign all sufficiently late endpoints simultaneously.
