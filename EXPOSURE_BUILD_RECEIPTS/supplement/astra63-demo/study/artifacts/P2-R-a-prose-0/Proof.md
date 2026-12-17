# Endpoint stability for a shifted prime-count inequality

Write $t=\log x$, $s=t-1$, and put
$$
p(u,c)=u^5+u^4+2u^3+6u^2+24u+c,\qquad
P_c(y)=y p(\log y,c)/(\log y)^6.
$$
Thus $P_0=S$. Define
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right).$$

## Endpoint theorem

Let $D>0$, $a,b\ge100$. Suppose $f$ is nonnegative and
$P_{-a}(y)\le f(y)\le P_b(y)$ for $y\ge e^D$. Then for every real
$x\ge e^{D+1}$,
$$
Y_f(x)\ge H(s;a,b)\ge H(D;a,b),\qquad
H(s;a,b)=\frac{(s+1)^5 p(s,-a)}{s^6}
-\frac{p(s+1,b)^2}{(s+1)^6}.
$$
A strict lower input gives a strict first inequality. This is a sharp
uniform constant for these closed envelopes if $p(D,-a)\ge0$:
take the lower value at $e^D$, the upper at $e^{D+1}$ and the upper
elsewhere in the range, extending by zero below it. For open envelopes
one can approach the same values from the interior.

Indeed $x/e\ge e^D$ and the square is increasing on nonnegative
arguments; substitution gives the first inequality. For the second,
the following positive decomposition is useful:
$$
1-H(s;a,b)=\sum_{i=1}^6\frac{C_i}{t^i}
+\frac{1}{t^6}\sum_{i=1}^6\frac{R_i}{s^i},
\quad t=s+1,
$$
where in increasing index order
$$
\begin{aligned}
C={}&(a+2b-134,\ 6a+2b-385,\ 21a+4b-812,\\
&56a+12b-1505,\ 126a+48b-3610,\ 252a+b^2-5861),\\
R={}&(462a-9032,\ 330a-4313,\ 165a-1388,\
55a-270,\ 11a-24,\ a).
\end{aligned}
$$
To verify, multiply by $s^6t^6$: in
$s^6(t^6+p(t,b)^2)-t^{11}p(s,-a)$ the terms below degree six
in $s$ give $\sum R_i s^{6-i}$; dividing the rest by $s^6$
and replacing $s$ by $t-1$ gives $\sum C_i t^{6-i}$ by expansion.
Every coefficient is positive, so the loss decreases with $s$.

In particular, if a center $g$ lies strictly between $P_L$ and $P_U$
and $|f(y)-g(y)|\le B y/(\log y)^6$ throughout the input range, use
$a=B-L,b=B+U$ (either can be rounded up to 100 if smaller).
When no rounding is necessary and $p(D,L-B)\ge0$, the bound is
also sharp over all such centers: approach the two center limits
independently and perturb outwards by the allowed amounts at the
two arguments, leaving the center unchanged elsewhere in range.

## Unconditional benchmark

Use the stipulated unconditional prime bracket
$P_{112}<\pi<P_{129}$ on $[e^{4096},\infty)$ (given as a consequence
of Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in
the prime number theorem*, arXiv:2206.12557v2, (3); the bracket itself
is taken as input). With $D=4096$, the following table gives
$\lfloor10^9 H(D;B-L,B+U)\rfloor$:
 
|$L$|$U$|$B$|floor|
|---:|---:|---:|---:|
|112|129|950|301034597|
|112|129|1087|200651947|
|112|129|1088|199919227|
|112|129|1360|619367|
|112|129|1361|−113353|
|119.75|120.25|950|307201459|
|119.75|120.25|1096|200224328|
|120.25|119.75|1097|199857968|
|119.75|120.25|1369|191749|
|120.25|119.75|1370|−174612|

For direct integer verification put $d=4096,h=d+1$,
$M=4p(d,L-B), N=4p(h,U+B)$. The entries are the Euclidean quotients
of $10^9(4h^{11}M-d^6N^2)$ by $16d^6h^6$.

Thus **$Y_f(x)>0.301034597$** at budget 950, including the endpoint.
Even 1087 suffices for $1/5$, and 1360 for uniform positivity.
The next integers fail for arbitrary centers in the supplied bracket,
not necessarily for primes. The admissible classes are nested by budget.

## Exact integer budget transitions for primes under RH

Assume RH only in this section. In fact
$P_{119.75}<\pi<P_{120.25}$ for $t\ge4096$.
By Schoenfeld, *Sharper bounds for the Chebyshev functions θ(x) and
ψ(x). II*, Math. Comp. 30 (1976), Corollary 1
(also stated in Johnston, arXiv:2109.02249v2, (1.1)),
$|\pi(y)-\operatorname{li}(y)|<\sqrt y\log y/(8\pi)$ for $y\ge2657$.
Apply at $e^{t/2}$ and $e^t$, both in range. The derivative in $u$
of $P_{120}(e^u)$ is $e^u/u-720e^u/u^7$. Subtracting the increments
of this function from those of the logarithmic integral gives
$$
|\pi(e^t)-P_{120}(e^t)|\le
(2+2t)e^{t/2}+720\int_{t/2}^t e^u/u^7\,du .
$$
Here both starting counts (actual and approximating) lie between zero
and $e^{t/2}$ by inspection, and the two Schoenfeld errors together
are below $2t e^{t/2}$. Since $(e^u/u^7)'\ge0.99e^u/u^7$ on this interval,
after scaling by $t^6e^{-t}$ the integral term contributes at most
$720/(0.99t)<0.18$. The other contribution is below $0.01$ since
$4t^7e^{-t/2}$ decreases and at 4096 is less than $2^{86-2048}$.
This proves the claimed bracket.

The last five rows now yield $Y_f>0.307201459$ at 950, and show
that **1096 and 1369** are the largest integer budgets for a uniform
bound of $1/5$ and for any positive uniform bound, respectively.
Indeed the rows with reversed limits are upper tests: at $e^D$
subtract the full allowed error from $\pi$, at $e^{D+1}$ add it, and
elsewhere use $\pi$. Nonnegativity follows from $D^5>1370$ and the
lower bracket. At $x=e^{D+1}$ substitution now gives the strict upper bound $Y_f<H(D;B-120.25,B+119.75)$, since the first
value is below its upper estimate and the second above its positive
lower estimate. Thus the next integers really fail.

## Growing errors: a critical slope (unconditional)

Allow the budget at $y$ to be $B(\log y)$, with $B(u)=u/3-6$.
Then **$Y_f(x)>3/t$** throughout the original output range.
Indeed the pointwise substitution uses $a=s/3-118$, $b=t/3+123$,
both above 100 and below $t/2$. In the loss formula
$C_1=t-19/3$, $C_2<8t/3$, $C_3<13t$, $C_4<34t$,
$C_5<87t$, $C_6<t^2$, and $\sum R_i<600t$.
Thus terms after the first two contribute less than $14/t^2$
(by $s>1$, $t>4096$), proving the assertion.

More generally for $B(u)=cu+O(1)$ nonnegative, $c\ge0$, the limit
of the pointwise infimum over admissible functions is $1-3c$.
For each sufficiently large $x$ the minimizing choices subtract
the error at $x/e$ and add it at $x$, leaving $\pi$ elsewhere:
the first value is positive since $s^5$ dominates $B(s)$.
Hence the minimum equals $H(s;a,b)$ with
$a=B(s)-k(s)$, $b=B(t)+k(t)$ where $\pi(e^u)=P_{k(u)}(e^u)$
and $112<k(u)<129$. The algebraic decomposition, valid regardless
of signs, gives the limit since $C_1/t\to3c$ and all other terms
vanish. Thus at slope $1/3$ even the positive example above has
no positive constant bound; above it one can force negative values
arbitrarily far out (even simultaneously along a sequence by spacing
the logarithms more than one unit apart).
