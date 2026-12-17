# Stability at a unit logarithmic shift

Write $t=\log x$, $r=t-1$, $e=\exp(1)$,
$Q(t)=t^5+t^4+2t^3+6t^2+24t$, $S(x)=xQ(t)/t^6$, and
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right).$$

**Endpoint criterion.** Let $A>0$, $a\ge140$, $b,k\ge0$.
For nonnegative functions with
$$Q(s)-a-ks\le s^6 f(y)/y\le Q(s)+b+ks
\qquad(s=\log y\ge A),$$
a sufficient condition for $Y_f(x)\ge c$ everywhere on $x\ge e^{A+1}$, for a prescribed $c\ge0$, is
$$H(A)\ge c,\qquad
H(r)=\frac{t^5}{r^6}(Q(r)-a-kr)-\frac{(Q(t)+b+kt)^2}{t^6},
\qquad t=r+1.$$
It is necessary too for this class if $Q(A)\ge a+kA$. Strict input inequalities give strict output under the same sufficient condition.

Indeed $s=r$ and $s=t$ are both admissible, hence $Y_f(x)\ge H(r)$ by nonnegativity, strictly for strict bounds. For necessity choose the upper edge everywhere on the ray except at $y=e^A$, where we choose the lower edge, and zero off the ray. This attains $H(A)$.

Put $z=1/r$, $W_b(z)=1+6z+16z^2+28z^3+51z^4+(34+b)z^5$.
Clearing denominators and expanding gives
$$(1+z)^6 H(r)=1-C(z)-k(1+z)^{11}
-2k(1+z)W_b(z)-k^2 z^4(1+z)^2,$$
where $C$ has zero constant and coefficients in degrees 1 through 12 respectively
$$\begin{array}{rr}
a+2b-140 &11a+12b-1070\\
55a+32b-3712 &165a+56b-7606\\
330a+102b-11272 &462a+b^2+68b-12308\\
462a-9032 &330a-4313\\
165a-1388 &55a-270\\
11a-24 &a.
\end{array}$$
For example, before expansion the numerator with denominator $r^6t^6$ is
$t^{11}(Q(r)-a-kr)-r^6(Q(t)+b+kt)^2$ and $(Q(t)+b)/r^5=W_b(z)$.
All displayed coefficients of $C$ are nonnegative. Thus $(1+z)^6(H(r)-c)$ is nonincreasing in $z>0$ and its sign at $1/A$ suffices.

**Prime counting application.** Use the granted unconditional bracket
$Q(s)-166<s^6\pi(y)/y<Q(s)+406$ for all real $y\ge e^{3400}$, with $\pi$ counting primes up to and including its argument. This is the supplied consequence of Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3). For
$$|f(y)-\pi(y)|\le (d+ks)y/s^6\quad(s\ge3400),\qquad d,k\ge0,$$
take $A=3400$, $a=166+d$, $b=406+d$. Here are rational comparisons (each by substitution, or multiply through by $(3400\cdot3401)^6$ and the squared common parameter denominator):
 
| $d$ | $k$ | open interval containing $H(3400)$ |
|---:|---:|---:|
|550|0|(.26618,.26619)|
|624|0|(.20085,.20086)|
|625|0|(.19997,.19998)|
|550|.022|(.20013,.20014)|
|550|.023|(.19713,.19714)|
|851|0|(.00046,.00047)|
|852|0|(-.00042,-.00041)|

In particular **$Y_f(x)>.26618$** for the requested budget on the entire closed ray, and even adding $.022y/s^5$ keeps $Y_f>1/5$. For pure sixth-order errors the largest integer budgets certified by this criterion for $1/5$ and positivity are 624 and 851 respectively, since $H(A)$ strictly decreases with $d$. Failures here concern the bracket method, not actual prime-counting counterexamples. Even strict edges can be approached at the two points by arbitrarily small inward perturbations (for these rows the lower edge at $A$ is positive).

**Further consequence: exact eventual sign transition.** For the same affine budgets, there is a common tail on which every admissible nonnegative $f$ has $Y_f>0$ exactly when
$$ k<1/3\quad\text{or}\quad k=1/3\ \text{and}\ d\le35/9.$$
A uniform strictly positive constant on some common tail exists exactly for $k<1/3$.

Indeed (3) of the cited paper, unconditionally for $y\ge2$, bounds
$|\pi(y)-\int_2^y du/\log u|$ by
$9.2211y\sqrt s\exp(-0.8476\sqrt s)$, which is $O(y/s^8)$ by exponential domination. With $P(w)=\sum_{j=0}^6 j!w^j$, this yields
$$\pi(y)=\frac ys(P(1/s)+O(s^{-7})).$$
In fact differentiating $yP(1/s)/s$ gives $1/s-7!/s^8$; the integrated remainder is $O(y/s^8)$ by splitting at $\sqrt y$, bounding the first part by a constant times $\sqrt y$ and the second by $2^8 y/s^8$.

At each sufficiently large $x$ the minimum over all $f$ is attained by subtracting the budget at $x/e$ and adding it at $x$, using $\pi$ elsewhere; both values are then positive. Put $u=1/t$, $v=u/(1-u)$. The minimum equals
$$u^{-4}\left(\frac{P(v)-kv^4-dv^5}{1-u}
-(P(u)+ku^4+du^5)^2\right)+O(u^3).$$
The numerator inside parentheses vanishes through degree three and has fourth coefficient $1-3k$. For $k=1/3$ the minimum is
$$(35/3-3d)u+(416/3-8d)u^2+O(u^3).$$
To check these expansions, the first term in parentheses has coefficient at degree $n\le6$ equal to $\sum_{j=0}^n\binom nj j!-k\binom n4-d\binom n5$, and the square uses ordinary convolution. At $d=35/9$ the quadratic coefficient is $968/9>0$. The asserted classifications follow from the first nonzero term, since a negative pointwise minimum arbitrarily far out precludes any common positive tail. In fact one function realizes those minima on a sequence by taking sufficiently large $x=e^{2n}$ for integer $n$, whose pairs of test points are disjoint.
