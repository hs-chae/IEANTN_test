# Stability of the strong Ramanujan difference

Write $t=\log x$, $z=1/t$, $u=1/(t-1)$ and
$P(v)=1+v+2v^2+6v^3+24v^4$, so $S(x)=xzP(z)$.
Use the granted unconditional input: for every real $y$ with $s=\log y\ge4096$,
$$
112<p(s):=\frac{s^6}{y}(\pi(y)-S(y))<129.
$$
Here $\pi(y)$ counts primes up to and including $y$. No RH is needed anywhere.

### An endpoint theorem

Define
$$
\begin{aligned}
G(a,u)&=(a-206)+(6a-517)u+(15a-583)u^2\\
 &\quad+(20a-398)u^3+(15a-150)u^4+(6a-24)u^5+a u^6,\\
H(b,z)&=72+2b+(132+2b)z+(288+4b)z^2\\
 &\quad+(576+12b)z^3+48b z^4+b^2z^5,\\
B(t;a,b)&=1-z(G(a,u)+H(b,z)).
\end{aligned}
$$
Let $T>1$, $a\ge206$, $b\ge0$. Suppose $f\ge0$ and at each $t\ge T$ we know only
$$
 f(x/e)\ge (x/e)u(P(u)-a u^5),\qquad
 f(x)\le xz(P(z)+b z^5).
$$
Then
$$
 Y_f(x):=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
 \ \ge\ B(t;a,b)\ \ge\ B(T;a,b).
$$
The first comparison is strict if either input is strict. Indeed, putting
$m=tf(x)/x$ and $n=te f(x/e)/x$ gives $z^4Y_f=n-m^2$.
Use $0\le m\le P(z)+b z^5$ and $n\ge(1+u)(P(u)-a u^5)$.
With $Q=1+2z+5z^2+16z^3+65z^4$, direct multiplication gives
$$
 (1+u)(P(u)-a u^5)=Q-z^5G(a,u),\qquad
 (P(z)+b z^5)^2=Q-z^4+z^5 H(b,z).
$$
For the first identity substitute $z=u/(1+u)$ and multiply by $(1+u)^5$.
Thus the pointwise comparison (even for arbitrary real $a,b$ satisfying the displayed input bounds) follows. For the uniform step all coefficients of both loss polynomials are nonnegative, and $z,u$ decrease. This proves the theorem. For a bracket with coefficients $L,U$ starting at log $A>0$, and errors from a nonnegative reference in that bracket bounded below and above by $-r_-,r_+$ in units $y/s^6$, take $T=A+1$, $a=\max(206,r_--L)$, $b=\max(0,U+r_+)$.

### Numerical conclusions and limits of the bracket

For a common radius $r$, put $D(r)=B(4097;r-112,129+r)$.
The following strict enclosures are in millionths:
$$
\begin{array}{c|rr}
r&10^6D(r)>&10^6D(r)<\\\hline
950&301034&301035\\
1087&200651&200652\\
1088&199919&199920\\
1360&619&620\\
1361&-114&-113
\end{array}
$$
For instance to verify all entries by integer arithmetic, set $d=4096$, $h=4097$, and let $g_i,h_i$ be the ascending coefficients of $G,H$ at the stated parameters. Divide
$$
10^6\left[h^6d^6-h^5\sum_{i=0}^6 g_i d^{6-i}
-d^6\sum_{i=0}^5 h_i h^{5-i}\right]
$$
by $h^6d^6$; the floor is the left entry and the remainder is positive.
Thus **$Y_f>0.301034$** throughout the requested closed range, and even $1087$ permits $1/5$. The lower bound still gives uniform positivity at $1360$.

For these rows $D$ is the exact infimum if only the bracket, not the identity of the reference, is imposed. At $t=4097$ set the reference coefficients at $t-1,t$ to $112+\epsilon,129-\epsilon$ respectively and elsewhere in the bracket to $120$. Set $f$ equal to the reference except for errors $-r,+r$ at those two arguments, extending both by zero below the range. This is nonnegative since $4096^5>1361$; let $\epsilon\downarrow0$ in the identities. Hence the next integers after $1087,1360$ respectively cannot give those guarantees from that information alone. This is not a counterexample about actual primes. For actual primes, using the opposite bracket edges gives upper tests: at the same pair, errors $-r,+r$ from $\pi$ yield
$Y_f<B(4097;r-129,112+r)$ by the same square comparison reversed. At $r=1105$ this is below $1/5$, and at $r=1378$ below zero (same integer test; nonnegativity as before).

### Further consequence: a sharp transition for growing errors about actual primes

Let the radius at log $s$ be $r(s)=cs+d$ with $c>0$, $d$ real (use its positive part if needed). The pointwise minimum over admissible functions for all sufficiently large $t$ is exactly
$$
 M(t)=B(t;r(t-1)-p(t-1),r(t)+p(t)).
$$
Indeed choose the negative and positive extreme errors at $x/e,x$ respectively and zero elsewhere; nonnegativity holds eventually because $r(s)=O(s)$ while the leading coefficient in error units is $s^5$. These choices can also be made simultaneously at any sequence of sufficiently large logs spaced by two.

For this refinement use A. Fiori, H. Kadiri and J. Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3): for $y\ge2$ the absolute error from $\int_2^y dv/\log v$ is at most $9.2211 y\sqrt{s}\exp(-0.8476\sqrt{s})$, hence $O(y/s^8)$. Differentiating $y\sum_{j=0}^6 j!/s^{j+1}$ gives $1/s-7!/s^8$; splitting the integral of $(\log v)^{-8}$ at $\sqrt y$ bounds it by $O(\sqrt y+y/s^8)$. Thus $p(s)=120+720/s+O(s^{-2})$.

With $a,b$ as in $M$, substitution gives
$$
\begin{aligned}
G(a,u)&=ct+d+5c-326+(15c+6d-1957)/t+O(t^{-2}),\\
H(b,z)&=2ct+2d+240+72+2c+(1812+2d+4c)/t+O(t^{-2}),\\
M(t)&=1-3c-(3d+7c-14)/t-(8d+19c-145)/t^2+O(t^{-3}).
\end{aligned}
$$
Here $u=z+z^2+O(z^3)$ and $b^2 z^5=O(z^3)$.
Consequently a fixed positive margin eventually holds exactly for $c<1/3$. At $c=1/3$ eventual strict positivity holds for all such functions exactly when $d\le35/9$: even at equality $M(t)\sim(968/9)t^{-2}$. In the negative cases the spaced construction gives a single function failing at arbitrarily large arguments. This transition is asymptotic, not a claim about the starting log $4097$.
