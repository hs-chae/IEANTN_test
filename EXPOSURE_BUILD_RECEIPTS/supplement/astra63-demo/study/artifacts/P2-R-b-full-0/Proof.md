# Stability of the strong Ramanujan difference

Write $t=\log x$, $s=t-1$, $u=1/t$, $w=1/s$, and
$$S(x)=x\sum_{j=0}^4 j!t^{-j-1},\qquad
Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right).$$
All conclusions are unconditional. The prime-counting input granted here is
$$112 < (\pi(x)-S(x))t^6/x <129\quad(t\ge4096),$$
where $\pi$ counts primes up to and including its argument.

## Constant errors: an endpoint rule

Suppose a reference function $g$ satisfies the same strict bracket with
constants $L,U$ instead of $112,129$ on $t\ge A>0$. Suppose $f\ge0$ and
$$-B_- \le (f(x)-g(x))t^6/x \le B_+$$
there, for nonnegative budgets. Set $a=B_- -L$, $b=B_++U$, and assume
$a\ge206$, $b\ge0$. Define
$$C=(a-206,5a-311,10a-272,10a-126,5a-24,a),$$
$$D=(2b+72,2b+132,4b+288,12b+576,48b,b^2).$$
Then for every $t\ge A+1$,
$$Y_f(x)>1-\sum_{k=1}^6(C_k w^k+D_k u^k)
\ge H:=1-\sum_{k=1}^6(C_k A^{-k}+D_k(A+1)^{-k}).$$

Indeed put $P_b(z)=1+z+2z^2+6z^3+24z^4+bz^5$.
The two evaluations are both in range, so $f(x)<xP_b(u)/t$ and
$f(x/e)>(x/e)P_{-a}(w)/s$. Nonnegativity permits squaring the upper bound.
With $Q=t^4+2t^3+5t^2+16t+64$, expansion gives
$$t^5 w P_{-a}(w)=Q+1-\sum C_k w^k,\qquad
t^4 P_b(u)^2=Q+\sum D_k u^k,$$
using $t=s+1$ in the first identity. Subtraction proves the first inequality;
all loss coefficients are nonnegative, proving the second.
Smaller budgets can always be enlarged to use this rule.

For $g=\pi$, $A=4096$, $L=112,U=129$, and $B_-=B_+=B$,
direct rational substitution gives
$$\begin{array}{c|c}
B & \text{open interval containing } H\\\hline
950 & (.30103,.30104)\\
1087 & (.20065,.20066)\\
1088 & (.19991,.19992)\\
1360 & (.00061,.00062)\\
1361 & (-.00012,-.00011)
\end{array}$$
(these comparisons may be checked by multiplying by $10^5(4096\cdot4097)^6$).
In particular **0.30103** works at budget 950, and **1/5** works even at 1087.

For $318\le B\le1361$ this $H$ is the exact infimum if one knows
only the bracket, i.e. allows arbitrary real reference functions satisfying it.
Indeed choose the normalized remainder of $g$ to be $112+\epsilon$ at
$e^{4096}$, $129-\epsilon$ at $e^{4097}$ and 120 elsewhere in range.
Apply the negative and positive extreme errors respectively at those points,
and zero elsewhere. These values of $f$ are positive for small $\epsilon>0$
(since $4096^5>1361$); set both functions to zero below range.
At $t=4097$ the result tends to $H$ as $\epsilon\downarrow0$.
Thus 1087 is the last integer budget guaranteeing 1/5 in this bracket model
(by nesting), not necessarily for actual primes.

## Growing errors: a sharp two-term threshold for primes

Consider nonnegative $f$ with
$$|f(x)-\pi(x)|\le (ct+d)x/t^6$$
on $t\ge4096$, for constants $c,d\ge0$. Eventual strict positivity
of $Y_f$ for every such $f$ holds exactly when
$$c<1/3\qquad\text{or}\qquad c=1/3,\quad d\le35/9.$$
In fact when $ct+d\le t/3+35/9$ at both log arguments $t,s$
and $t\ge10001$, one has $Y_f(x)>25/t^2$.

For this refinement we first verify
$$719<\left(\pi(x)-S(x)-120x/t^6\right)t^7/x<721\quad(t\ge10000).$$
Use Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the
prime number theorem*, arXiv:2206.12557v2, (3) and the definition after (1):
for $x\ge2$, $|\pi(x)-\int_2^x dy/\log y|\le
9.2211x\sqrt t\exp(-0.8476\sqrt t)$.
After scaling by $t^7/x$ this is below $1/10$: $9.2211 z^{15}e^{-0.8476z}$
decreases for $z\ge100$ by differentiation and at 100 is
below $10^{31}/(2.7)^{84}<1/10$.
Put $R(x)=x\sum_{j=0}^6 j!t^{-j-1}$, so $R'=1/t-5040/t^8$.
At $x_0=e^{5000}$ the integral and $R$ each lie between 0 and $2x_0$.
Their difference there contributes at most $2t^7e^{5000-t}<1/10$
after scaling (decreasing from $t=10000$). The remaining difference
is $5040\int_{x_0}^x(\log y)^{-8}dy$; differentiating $y/(\log y)^8$
bounds this by $5040x/(t^8(1-8/5000))$, contributing less than $0.51$.
This proves the refinement.

For the critical pair, let $P_\pm$ now denote degree-six polynomials
with ascending coefficients
$$(1,1,2,6,24\pm1/3,120\pm35/9,720\pm1).$$
The refined bracket and the two budget comparisons imply
$$Y_f(x)>u^{-4}\left((1-u)^{-1}P_-(u/(1-u))-P_+(u)^2\right).$$
The first series has nonnegative coefficients, with coefficient of $u^k$
equal to $\sum_{j\le k}\binom{k}{j}[z^j]P_-(z)$ by the binomial series.
Through degree five both terms in parentheses have coefficients
$(1,2,5,16,194/3,2884/9)$; at degree six they have respectively
$5783/3$ and $16408/9$. The squared polynomial's higher terms total
at most $u^7 P_+(1)^2<880^2u^7$. Thus the difference divided by $u^4$
exceeds $(5783/3-16408/9-880^2/10000)u^2>25u^2$.

For necessity take $t_n=10002+3n$ for positive integers $n$ sufficiently
large. Set $f$ equal to $\pi$ except at $e^{t_n}$ and $e^{t_n-1}$, taking
the full positive and full negative errors there respectively. These pairs
are disjoint and the values are eventually positive by the refined bracket.
At $t=t_n$ the last series calculation now gives an equality with
$1/3,35/9$ replaced by $c,d$ and both degree-six coefficients replaced
by possibly different numbers in $(719,721)$. In particular
$$Y_f(e^{t_n})=1-3c+(14-7c-3d)/t_n+O_{c,d}(t_n^{-2}),$$
since at degrees four and five the first term has coefficients
$65-c,326-5c-d$ and the square has $64+2c,312+2c+2d$.
The bounded remainders follow from the same convergent expansions
on $0\le u\le1/2$ with bounded polynomial coefficients.
This is eventually negative for either excluded case. No regularity
or Riemann hypothesis is used.
