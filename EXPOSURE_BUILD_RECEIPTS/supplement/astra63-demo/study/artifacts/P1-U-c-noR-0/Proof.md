# A sharp endpoint test for a Ramanujan inequality

Write \(P(z)=1+z+2z^2+6z^3+24z^4\), so \(S(x)=xzP(z)\)
at \(z=1/\log x\). The sole prime input is the supplied unconditional
bracket (attributed to Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2,
(3), followed by integration by parts). Namely, for every real
\(x\ge e^{3400}\), \(g=\pi\) satisfies
\[
 S(x)-166xz^6 < g(x) < S(x)+406xz^6.
\]
We take this bracket itself as granted.

**Endpoint theorem.** Let \(A\ge 3400\) and suppose the same bracket holds
for any real-valued \(g\) on \([e^A,\infty)\).
Allow any nonnegative function \(f\) with
\[
 |f(x)-g(x)|\le (B+c\log x)xz^6
 \qquad(x\ge e^A),\qquad B,c\ge0.
\]
For \(t>1\) put \(z=1/t,\ w=1/(t-1)\) and define
\[
 H(t)=z^{-4}\left[(1+w)(P(w)-cw^4-(166+B)w^5)
       -(P(z)+cz^4+(406+B)z^5)^2\right].
\]
For any \(q\ge0\), if \(H(A+1)\ge q\), then for every real
\(x\ge e^{A+1}\),
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right)
 > q,\qquad t=\log x.
\]
In particular one can take \(q=H(A+1)\) whenever nonnegative.
The test is necessary as well for a guarantee over **all** such bracket
functions, not necessarily for the specific prime counter.

**Proof.** Since \(x/e\ge e^A\), use the lower bound there and the
upper bound at \(x\), which may be squared since \(f\ge0\).
Using \(w/z=1+w\) gives \(Y_f(x)>H(t)\).

For the endpoint reduction put \(L=166+B, U=406+B\). As \(z=w/(1+w)\),
\[
 (1+w)^6(H(t)-q)
 =D(w)-Lw(1+w)^{11}-2UwR(w)-q(1+w)^6
 -c[(1+w)^{11}+2(1+w)R(w)]-w^4[c(1+w)+Uw]^2,
\]
where \(R(w)=(1+w)^5P(w/(1+w))\) has nonnegative coefficients.
For clarity, \(D\) is given by
\[
 w^4D(w)=(1+w)^{11}P(w)-R(w)^2.
\]
Multiplication gives its coefficients in ascending order:
\[
 (1,140,1070,3712,7606,11272,12308,9032,4313,1388,270,24,0).
\]
Each entry at index \(1\le i\le12\) is less than
\(166\binom{11}{i-1}\). Hence every nonconstant coefficient
on the right of the endpoint identity is negative. This polynomial is
therefore least on \([0,1/A]\) at \(1/A\), proving the claim.

If \(H(A+1)<q\), fix \(x=e^{A+1}\). Take \(g=S\) except at
\(x/e,x\), where it is respectively just above the lower bracket
edge and just below the upper edge. Use \(f=g\) elsewhere on the ray,
and at those two points subtract and add the full allowed errors,
respectively, clipping below at zero. Extend by zero below the ray.
The base bracket is positive since \(166z^5<1\).
As the two distances to the edges tend to zero, the limiting value
of \(Y_f\) is \(H(A+1)\) if the lower perturbed edge is nonnegative;
otherwise it is strictly negative because only the negative square
remains. In both cases some admissible pair fails the claim. This
also proves sharpness of the nonnegative endpoint bound.

**Tests.** With \(A=3400,c=0\), direct rational substitution gives
the following enclosures, with the indicated integer \(m\) satisfying
\(m<10^6 H(3401)<m+1\):
\[
\begin{array}{c|rrrrr}
 B&550&624&625&851&852\\\hline
 m&266182&200856&199973&463&-419
\end{array}
\]
For example these checks amount to comparing
\(10^6[(3401)^{11}P(1/3400)-(3401)^{11}L/3400^5
 -3400(3401)^{10}(P(1/3401)+U/3401^5)^2]\)
with \(m\) and \(m+1\) times \(3400(3401)^6\).
Thus the requested bound holds even with 0.266182 in place of 1/5.
The largest integer budgets certified by the bracket alone for 1/5
and for positivity are respectively 624 and 851 (larger budgets
include smaller ones).

**Further consequence: critical order of the perturbation.**
For fixed \(B,c\), a uniform positive margin for all perturbations of
the actual prime counter on some sufficiently late ray exists exactly
when \(c<1/3\). Indeed \(H(t)\to1-3c\) by the polynomial identity,
so for \(c<1/3\) any smaller positive margin is certified by increasing
\(A\) until the explicit test passes. Conversely take \(x_n=e^{3400+2n}\),
\(n\ge1\), and perturb \(\pi\) upwards by the full error at \(x_n\)
and downwards by the full error at \(x_n/e\), clipping at zero and
leaving it unchanged elsewhere. These points are distinct and clipping
is eventually inactive by the bracket. At \(x_n\) the difference from
\(H(t)\) tends to zero: in its first parenthesis the correction is
bounded by \(572w^5\), and inside the square it is bounded by
\(572z^5\), with both squared bases tending to one. After the factor
\(z^{-4}\) these effects vanish. Thus even for the actual primes the
best asymptotic uniform margin (supremum over starting points) is
\(1-3c\) when positive, and no positive margin survives at or above
the critical slope.
