# Stability at two logarithmic arguments

Write $e=\exp(1)$, $t=\log x$, $S(x)=x\sum_{j=0}^4 j!/t^{j+1}$,
$\pi(x)=\#\{p\le x:p\text{ prime}\}$ and
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right).$$
The only prime input used is the supplied unconditional theorem
$$112<(\pi(x)-S(x))t^6/x<129\qquad(t\ge4096).$$
This is taken as granted, not rederived (its stated source is A. Fiori,
H. Kadiri and J. Swidinsky, *Sharper bounds for the error term in the
prime number theorem*, arXiv:2206.12557v2, (3), followed by integration by parts).

## A sharp interval principle

Let $T>1$, $d\ge206$, $b\ge0$. Suppose $f\ge0$ and
$$-d\le (f(x)-S(x))t^6/x\le b\qquad(t\ge T-1).$$
For $t\ge T$ set $u=1/t$, $v=1/(1-u)$, and put
$$Q_c(z)=1+z+2z^2+6z^3+24z^4+cz^5,$$
$$H(d,b;t)=\frac{vQ_{-d}(uv)-Q_b(u)^2}{u^4}.$$
Then
$$Y_f(x)\ge H(d,b;t)\ge H(d,b;T).$$
The first inequality uses just the lower constraint at $x/e$ and the upper
at $x$, so either one strict makes it strict. Indeed $\log(x/e)=t-1$,
$uv=1/(t-1)$, and $tf(x)/x$ is nonnegative and at most $Q_b(u)$,
while $etf(x/e)/x\ge vQ_{-d}(uv)$. Substitution proves the claim.
If $d\le (T-1)^5$, the constant is best possible for this closed interval
class: the lower endpoint at $x=e^{T-1}$ is nonnegative and we can take
that value there and the upper endpoint everywhere else in range,
zero outside.

For monotonicity use the exact identity
$$H=1-(d+2b-134)u-u^2(D_d(v)+B_b(u)),$$
where
$$D_d(v)=(d-206)v+(d-141)v^2+(d-92)v^3+(d-54)v^4+(d-24)v^5+dv^6,$$
$$B_b(u)=132+2b+(288+4b)u+(576+12b)u^2+48bu^3+b^2u^4.$$
Indeed $Q_b(u)^2$ through degree five has coefficients
$1,2,5,16,64,72+2b$, with remainder $u^6 B_b(u)$.
For $vQ_{-d}(uv)$ the corresponding list is $1,2,5,16,65,206-d$,
with remainder $-u^6D_d(v)$, as checked by multiplying by $(1-u)^6$.
All subtracted terms in the identity have nonnegative coefficients in
$u,v$, both of which decrease with $t$. This proves the second inequality.

## Budgets and obstruction

For $|f-\pi|\le r x/t^6$ on $t\ge4096$, use $T=4097$,
$d=r-112$, $b=r+129$ for $r\ge318$ (smaller budgets can be
enlarged). Thus for **950** the uniform bound is strictly above **0.301**,
including the left endpoint. More generally the following rational
checks give stability and limits. Each row bounds $H(d,b;4097)$;
to verify by integer arithmetic put $n=4097$, $m=n-1$,
$P_c(k)=k^5+k^4+2k^3+6k^2+24k+c$ and compare
$n^6P_{-d}(m)n^5-m^6P_b(n)^2$ with the endpoints times
$m^6 n^6$.

| $d$ | $b$ | lower | upper |
|---:|---:|---:|---:|
|838|1079|0.301|0.302|
|975|1216|0.2006|0.2007|
|976|1217|0.1999|0.2000|
|1248|1489|0.0006|0.0007|
|1249|1490|−0.0002|−0.0001|

In particular 1087 suffices for the target and 1360 for positivity.
Conversely, 1105 fails for the target and 1378 fails for positivity:
take $f=\pi+r x/t^6$ in range except at $x=e^{4096}$, where
we subtract instead of adding, and set $f=0$ outside. This is nonnegative
since $4096^5>r$. At $x=e^{4097}$ the opposite sides of the prime
bracket now give $Y_f(x)<H(r-129,r+112;4097)$, using positivity of
$Q_{r+112}$ when squaring. These are rows three and five respectively.

## Critical growth

Even the growing budget $r(t)=t/3-5$ gives $Y_f(x)>1/(2t)$
throughout the same range. Apply the pointwise inequality with
$d=(t-1)/3-117$ and $b=t/3+124$. Then
$1-(d+2b-134)u=10u/3$.
Since $v^6\le(4097/4096)^6<1.002$, $D_d(v)\le6dv^6<2.004t$.
Also $b<0.365t$, and
$$B_b(u)/t\le132u+0.730+(288u+1.46)u+
(576u+4.38)u^2+17.52u^3+0.365^2u^3<0.77$$
by $u\le1/4097$. Substitution gives the assertion.

The slope cannot be increased: for any $c>1/3$ and fixed $k$,
a budget $ct-k$ (on any sufficiently late tail) admits failures
arbitrarily far out. Add the full allowed error to $\pi$ at $t=2j$
and subtract it at $t=2j-1$ for all sufficiently large integers $j$,
leaving $\pi$ elsewhere. Nonnegativity follows eventually from
$t^5>ct-k$. At even arguments the upper estimate as in the obstruction
above is $H(c(t-1)-k-129,ct-k+112;t)$, tending to $1-3c$
by the identity ($D,B=O(t)$). The same example for $c=1/3,k=5$
shows that no uniform positive constant replaces the decaying bound there.
