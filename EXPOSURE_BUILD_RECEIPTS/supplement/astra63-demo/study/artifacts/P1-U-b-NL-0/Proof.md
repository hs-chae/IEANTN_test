# A one-point test for robust Ramanujan inequalities

Put \(p(z)=z^5+z^4+2z^3+6z^2+24z\), so \(S(x)=xp(\log x)/(\log x)^6\).
The only number-theoretic input is the granted unconditional bracket
\[
 S(x)-166 x/(\log x)^6<\pi(x)<S(x)+406 x/(\log x)^6
 \quad(x\ge e^{3400}),
\]
attributed in the hypothesis to integration by parts from Fiori, Kadiri
and Swidinsky, arXiv:2206.12557v2, (3). We use the bracket itself as given.

## Transfer theorem

Let \(A>0,\ a,b\ge0\), and suppose a nonnegative function satisfies
\[
 p(z)-166-a < z^6 f(e^z)/e^z < p(z)+406+b\qquad(z\ge A).
\]
For \(s>0\) put \(t=s+1\) and
\[
 R(s;a,b)=\frac{t^{11}(p(s)-166-a)-s^6(p(t)+406+b)^2}{s^6t^6}.
\]
For **any** target \(c\ge0\) such that \(R(A;a,b)\ge c\), one has
\[
 Y_f(x):=\frac{(\log x)^6}{x^2}
 \left(\frac{ex}{\log x}f(x/e)-f(x)^2\right)>c
 \qquad(x\ge e^{A+1}).
\]
In particular one can use the explicit bound \(c=R(A;a,b)\) whenever nonnegative.
With closed envelopes the conclusion holds with a weak inequality.

Indeed for such \(x\), take \(t=\log x\), so \(s=t-1\ge A\).
Writing \(F(z)=z^6 f(e^z)/e^z\), cancellation gives
\[
 Y_f(x)=t^5 F(s)/s^6-F(t)^2/t^6>R(s;a,b)
\]
by the envelopes and nonnegativity. To control all real \(s\ge A\), the key identity is
\[
 (1+1/s)^6 R(s;a,b)=1-\sum_{i=1}^{12}d_i/s^i,
\]
where, in order, the coefficients are
\[
\begin{array}{r}
838+a+2b\\
5628+11a+12b\\
18410+55a+32b\\
42520+165a+56b\\
84920+330a+102b\\
256828+462a+880b+b^2\\
67660+462a\\
50467+330a\\
26002+165a\\
8860+55a\\
1802+11a\\
166+a .
\end{array}
\]
This follows by expanding \(s^{12}-(s+1)^{11}(p(s)-166-a)
+s^6(p(s+1)+406+b)^2\): the displayed entries multiply
\(s^{12-i}\), all other coefficients vanishing.
Every entry is positive. Thus the right side increases, whereas
\(c(1+1/s)^6\) does not increase. Their comparison at \(A\) proves the claim.

For \(p(A)\ge166+a\) the test is also necessary for a uniform lower
bound \(Y_f\ge c\) based on these envelopes alone. In fact set
\(F(A)=p(A)-166-a+\epsilon\) and
\(F(A+1)=p(A+1)+406+b-\epsilon\), taking \(F=p\) elsewhere on
\([A,\infty)\), for \(0<\epsilon<1\). Recover \(f\) by the scaling
and take it zero below \(e^A\). These admissible examples have
\(Y_f(e^{A+1})\to R(A;a,b)\). They can even be realized as
perturbations of an unspecified center satisfying the original strict
bracket on this range: add \(a\) to the first scaled value and subtract
\(b\) from the second to define the scaled center.

## Application and checks

For \(A\ge3400\), allowing
\(-a x/(\log x)^6\le f(x)-\pi(x)\le b x/(\log x)^6\)
on \(x\ge e^A\) gives precisely the required strict inclusions by addition.
For symmetric budgets the following exact checks are given as floors:
\[
\begin{array}{c|r}
 B&\lfloor10^6 R(3400;B,B)\rfloor\\\hline
550&266182\\
624&200856\\
625&199973\\
851&463\\
852&-419
\end{array}
\]
To reproduce each entry, divide
\(10^6[3401^{11}(p(3400)-166-B)-3400^6(p(3401)+406+B)^2]\)
by \((3400\cdot3401)^6\), rounding down.
Thus **\(Y_f>0.266182\)** throughout the requested range including the endpoint.
The target \(1/5\) still holds at budget 624; 851 still gives a
positive constant. Since \(R\) decreases strictly in the common budget,
these are the largest integer budgets for those two guarantees from
the envelopes alone (failure examples at the next integers also apply
to larger budgets). This is not a claim of optimality for primes.

## Further consequences for actual primes

The opposite ends of the granted bracket give obstructions too. For
\(B=1197\) or \(1424\), perturb \(\pi\) by the full negative budget at
\(e^{3400}\), the full positive budget at \(e^{3401}\), and zero elsewhere.
Nonnegativity follows from \(p(3400)>166+1424\).
Since \(406+166=572\), the first scaled value is strictly **below**
\(p(3400)-166-(B-572)\), the second strictly **above**
\(p(3401)+406+(B-572)\). Hence at the endpoint
\(Y_f<R(3400;B-572,B-572)\): the two cases violate respectively
the target and positivity by the table.

### Sharp critical decay

For fixed \(K>0\) and real \(q\), impose instead
\(|f(x)-\pi(x)|\le Kx/(\log x)^q\) on \(x\ge e^{3400}\).
The limit as \(x\to\infty\) of the pointwise infimum of \(Y_f(x)\)
over admissible functions is
\[
 \begin{cases}1&q>5,\\1-3K&q=5,\\-\infty&q<5.\end{cases}
\]
In particular at exponent five a uniform eventual positive constant
exists exactly when \(K<1/3\).

Indeed \(Y_\pi\to1\): the pair comparison gives lower bound
\(R(s;0,0)\) and upper bound \(R(s;-572,-572)\) by reversing
the choices of bracket endpoints (the lower endpoint being squared is positive).
Both tend to one by the algebraic identity, which holds for arbitrary real
parameters. Also \(t\pi(x)/x\to1\) directly from the bracket.
For \(q\ge5\), eventually the full negative error at \(x/e\)
preserves nonnegativity by this last limit. Taking it and the full
positive error at \(x\), leaving other values unchanged, minimizes
\(Y_f(x)\) by its two monotonicities. The decrease from \(Y_\pi(x)\)
is exactly
\[
 Kt^5/(t-1)^q + 2K(t\pi(x)/x)t^{5-q}+K^2t^{6-2q},
\]
giving the stated limits. For \(q<5\) take only the positive error at
\(x\); the middle term alone then forces divergence of the decrease.
These extremal behaviors can even occur along a sequence for one
function per choice of parameters: implement the indicated changes
simultaneously for all sufficiently large \(x=e^{2n}\) with integer \(n\),
since the pairs are disjoint.
