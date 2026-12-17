# Stability of the strong Ramanujan gap

Let $e=\exp(1)$, $t=\log x$, $S(x)=x\sum_{j=0}^4 j!/t^{j+1}$ and
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right).$$
The only prime-number input is the stipulated unconditional bracket: for the number
$\pi(y)$ of primes at most $y$, at every real $y\ge e^{4096}$,
$$112< (\pi(y)-S(y))(\log y)^6/y <129.$$
We take this as given, not needing its derivation (attributed to A. Fiori, H. Kadiri and J. Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3), p. 2, with integration by parts).

## Endpoint transfer

Suppose the same bracket holds for a real function $g$ with constants $L,U$ instead of $112,129$ and threshold $e^A$, $A>0$. Allow a nonnegative function $f$ with
$$-D_-(s)\le (f(y)-g(y))s^6/y\le D_+(s),\qquad s=\log y\ge A,$$
where the budgets are nonnegative. Put
$$P_c(r)=r^5+r^4+2r^3+6r^2+24r+c,\qquad
H(r,a,b)=\frac{(r+1)^{11}P_a(r)-r^6 P_b(r+1)^2}{r^6(r+1)^6}.$$
Then, for $r=t-1\ge A$,
$$Y_f(x)>H(r,L-D_-(r),U+D_+(r+1)).$$
Indeed $f(x/e)>(x/e)P_a(r)/r^6$ and $0\le f(x)<xP_b(t)/t^6$ for these arguments $a,b$. Substitution proves the claim, including at $r=A$.

**Constant-budget rule.** With constant budgets write $a=L-D_-$, $b=U+D_+$. If $a\le-100$, $b\ge100$ and $H(A,a,b)\ge h\ge0$, then $Y_f(x)>h$ throughout. In particular one can take the endpoint value itself whenever nonnegative.

To prove this, put $z=1/r$,
$$p_a=1+z+2z^2+6z^3+24z^4+az^5,\quad
q_b=1+6z+16z^2+28z^3+51z^4+(34+b)z^5.$$
These are $z^5P_a(r)$ and $z^5P_b(r+1)$. Thus
$$H=\frac{(1+z)^{11}p_a-q_b^2}{z^4(1+z)^6}.$$
In the numerator coefficients below degree four vanish; the coefficient at four is 1. For degrees $k=5,\ldots,16$ they are
$$C_k+a\binom{11}{k-5}-2b[z^{k-5}]q_0-b^2\mathbf1_{k=10},$$
where by multiplication the $C_k$ in order are
$$140,1070,3712,7606,11272,12308,9032,4313,1388,270,24,0.$$
All twelve coefficients are negative (substitute $a=-100,b=100$ for upper bounds). Hence after division by $z^4$ the numerator is decreasing in $z$, while $(1+z)^6$ increases. The inequality against $h(1+z)^6$ at $1/A$ persists for $0<z\le1/A$, as claimed.

## Tests and limits for actual primes

Take $g=\pi$ and constant symmetric budget $D$. Here are exact open intervals for $10^5 H(4096,112-D,129+D)$:
 
| $D$ | interval |
|---:|---:|
|950|(30103,30104)|
|1087|(20065,20066)|
|1088|(19991,19992)|
|1360|(61,62)|
|1361|(-12,-11)|

For direct integer checks, each row with left endpoint $m$ says
$$0<10^5(4097^{11}P_{112-D}(4096)-4096^6P_{129+D}(4097)^2)-mB<B,\quad B=(4096\cdot4097)^6.$$
Thus **$Y_f>0.30103$ for budget 950**, and even 1087 gives more than $1/5$; 1360 still gives a positive uniform margin. Smaller budgets inherit each guarantee by inclusion.

The two failed endpoint tests also give genuine obstructions after increasing the tested budgets by 17. Indeed at $x=e^{4097}$ take $f=\pi$ except for subtracting $D y/(\log y)^6$ at $y=x/e$ and adding it at $y=x$, for $D=1105$ or $1378$. Nonnegativity follows from $P_{112-D}(4096)>0$. The opposite sides of the prime bracket now give
$$Y_f(x)<H(4096,129-D,112+D),$$
since the lower comparison at $x$ is positive. These are precisely the rows for 1088 and 1361. Thus 1105 fails the target and 1378 fails even positivity. No exact cutoff for actual primes between these bounds is asserted.

## Critical growth of the budget

For actual primes allow symmetric $D(s)=\max(0,\lambda s-43/9)$ with $\lambda\ge0$. A uniform positive margin on $x\ge e^{4097}$ exists **if and only if $\lambda<1/3$**. At the critical slope even a constant subtraction matters: with
$$D(s)=s/3-43/9$$
one has $Y_f(x)>800/(\log x-1)^2$ everywhere in that domain, but no uniform positive margin.

Here are details. For $D(s)=s/3-c$ use the lower transfer. In the two polynomials above replace $24,51$ by $24-1/3,51+1/3$ respectively, and use constant parameters $a=112+c,b=129-c+1/3$ (this absorbs the terms in $r$). Degrees below five of the numerator now vanish and degree five gives $3c-43/3$. At $c=43/9$ the coefficients in degrees six through sixteen, multiplied by 81, are
$$67302,492102,1600164,2984388,3411839,5092740,3466368,1671678,541818,105966,9459.$$
Thus $H\ge (7478/9)z^2/(1+z)^6>800z^2$ since $0<z\le1/4096$.

For $\lambda<1/3$ reducing the budget from the critical one increases the lower bound $H$ by at least
$$\frac{(r+1)^5}{r^6}\min\{(1/3-\lambda)r,r/3-43/9\}
\ge\min\{1/3-\lambda,1/3-43/(9\cdot4096)\}>0.$$
This uses only the gain in the first term; the squared upper comparator stays positive and cannot increase.

Finally for each sufficiently large $r$ apply the two-point adverse construction above with $x=e^{r+1}$ and the respective budgets $D(r),D(r+1)$. Both lower comparators are positive because their polynomials have leading term $r^5$ and the budgets are only linear. Then
$$Y_f(x)<H(r,129-D(r),112+D(r+1))\longrightarrow 1-3\lambda.$$
Indeed for $\lambda>0$ the coefficients $24,51$ become $24-\lambda,51+\lambda$, leaving degrees below four zero and changing degree four to $1-3\lambda$; for zero slope use the original expansion. This rules out any uniform positive margin at or above the critical slope, and forces possible negative gaps above it. The functions may vary with $r$ since the margin must hold for all of them.

## What the bracket alone can certify

For arbitrary centers $g$ satisfying the given bracket, the lower transfer at a fixed $x$ is sharp whenever $P_{112-D_-(r)}(r)>0$. Indeed take $g(y)=yP_{c(y)}(s)/s^6$ above and including the threshold, with $c=120$ except at $x/e,x$ where it is respectively $112+\epsilon,129-\epsilon$, $0<\epsilon<1$. Set $g=0$ below threshold. Perturb at those two points by the full permitted amounts down and up, respectively. The resulting nonnegative functions have gaps tending to the transfer bound by continuity in $\epsilon$. Thus the 1088 and 1361 tests really exclude corresponding guarantees based only on that bracket for general centers. Likewise for any fixed $c<43/9$ in the critical affine budget, degree five is negative, so the bound is negative for sufficiently large $r$, and the same construction applies. This sharpness of the subtraction is for general centers, not necessarily primes.
