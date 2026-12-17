# Two-point stability of the strong Ramanujan inequality

Let $e=\exp(1)$, $t=\log x$, $w=t-1$, and
$$B(s)=s^5+s^4+2s^3+6s^2+24s,\qquad S(x)=xB(t)/t^6.$$
Use the granted unconditional input, with $\pi$ counting primes up to and including its argument:
$$112< (\pi(x)-S(x))t^6/x <129\qquad(t\ge4096).$$
This is taken directly as given; its stated provenance is Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3), with integration by parts. No other number-theoretic result is needed.

## Local transfer

For any real-valued $f$ put $C(s)=s^6 f(e^s)/e^s-B(s)$ and let $l=C(w),\ u=C(t)$. Whenever $t\ge4097$ and $|l|,|u|\le t$,
$$
\left|t(Y_f(x)-1)-(134+l-2u)\right|<11,
\qquad
Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right).
$$
Indeed $tY_f=t^6(B(w)+l)/w^6-(B(t)+u)^2/t^5$.
By multiplication,
$$
t^6(w^4+w^3+2w^2+6w+24)
=w^5(t^5+2t^4+5t^3+16t^2+65t+206)+R,
$$
where $R=517w^4+583w^3+398w^2+150w+24$,
and
$$B(t)^2=t^5(t^5+2t^4+5t^3+16t^2+64t+72)+D,
\qquad D=132t^4+288t^3+576t^2.$$
Thus the signed error is
$$R/w^5-D/t^5+((t/w)^6-1)l-2(B(t)/t^5-1)u-u^2/t^5.$$
The first two fractions are positive and bounded respectively by $1672/w$ and $996/t$. Their difference has magnitude below $1/2$.
Also
$$0<t((t/w)^6-1)\le (1+1/w)(6+57/w)<7,$$
by the binomial expansion, and
$0<2t(B(t)/t^5-1)\le2(1+32/t)<5/2$.
Finally $u^2/t^5\le1/t^3<1/2$. Adding gives the claim.

## Error budgets

Write $d(s)=s^6(f(e^s)-\pi(e^s))/e^s$. For $|d(w)|,|d(t)|\le t-129$ the input ensures the local hypotheses. Substitution yields
$$
-23<t(Y_f-1)-d(w)+2d(t)<50.
$$
In particular with respective absolute budgets $a,b\le t-129$ one has
$Y_f>1-(23+a+2b)/t$. Thus a common constant budget $H\ge0$ gives the uniform lower bound
$1-(23+3H)/T$ for $t\ge T\ge\max(4097,129+H)$, provided the budget holds from $T-1$ on in log scale.
At $T=4097$, $H=950$ gives $1224/4097>1/5$; even $H=1084$ gives $822/4097>1/5$.
Conversely $H=1110$ cannot guarantee $1/5$: at $t=4097$ choose $d(t)=1110,d(w)=-1110$, taking $f=\pi$ elsewhere. This is nonnegative since $B(w)>1110$, and gives $Y_f<817/4097<1/5$.

## Sharp asymptotic threshold at a different scale

For $0\le c\le1/2$ consider all nonnegative functions with
$|f(x)-\pi(x)|\le c x/t^5$ for $t\ge4096$. Then
$$\min_f\liminf_{x\to\infty}Y_f(x)=1-3c.$$
Indeed the budgets $cw,ct$ are admissible and give
$Y_f>1-3c+(c-23)/t$.
For a single witness set $d(s)=cs$ at even integers $s\ge4096$, $d(s)=-cs$ at odd integers there, and take $f=\pi$ elsewhere. This defines a nonnegative function by $B(s)\ge s^5$. Along even integers $t\ge4098$, $Y_f<1-3c+(c+50)/t$, proving attainment. Hence a positive uniform margin on some common tail exists exactly for $c<1/3$ (larger budgets also contain the critical witness). The distinction is about a uniform margin, not strict sign at equality.
