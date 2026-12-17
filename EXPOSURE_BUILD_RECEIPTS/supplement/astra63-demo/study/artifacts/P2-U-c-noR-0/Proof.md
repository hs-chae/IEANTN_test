# Stability under independent errors

Write $e=\exp(1)$, $t=\log x$, $p(z)=1+z+2z^2+6z^3+24z^4$,
$S(x)=xp(1/t)/t$, and
$$Y_f(x)=t^6 x^{-2}((ex/t)f(x/e)-f(x)^2).$$
Take as given the unconditional input of the problem: for real $t\ge4096$,
the prime count $\pi(x)$ is strictly between $S(x)+a x/t^6$ and
$S(x)+b x/t^6$, with $a=112,b=129$.

## Exact transfer theorem

More generally suppose a reference function $g$ has that bracket (weak
inequalities suffice) with parameters $a,b$ for $t\ge A\ge4096$.
Suppose $f\ge0$ and
$$-B_-x/t^6\le f(x)-g(x)\le B_+x/t^6$$
there, with nonnegative budgets. Write $L=B_--a$, $U=b+B_+$,
$v=1/(t-1)$, $r=1/t=v/(1+v)$, and set
$$D(z)=206+311z+272z^2+126z^3+24z^4,\quad
C(z)=72+132z+288z^2+576z^3.$$
For $t\ge T\ge A+1$ one has
$$Y_f(x)\ge H(v):=1+vD(v)-Lv(1+v)^5-r[C(r)+U(2p(r)+Ur^5)].$$
If $L\ge0,U\ge110$, then
$$Y_f(x)\ge H(1/(T-1)).$$
This constant is optimal given only the weak bracket and error conditions
when $a\le b$, $b\ge0$, $0\le L\le A^5$ and $U\ge110$.

Indeed, with $F(x)=tf(x)/x$ we have
$r^4Y_f=(1+v)F(x/e)-F(x)^2$.
Use $F(x/e)\ge p(v)-Lv^5$ and $0\le F(x)\le p(r)+Ur^5$.
Direct multiplication gives
$$ (1+v)p(v)=1+2r+5r^2+16r^3+65r^4+r^4 vD(v),$$
$$p(r)^2=1+2r+5r^2+16r^3+64r^4+r^5C(r)$$
(the first identity follows on multiplying by $(1+v)^4$).
This proves the pointwise formula, also valid with budgets evaluated
separately at the two arguments. On $[0,1/4096]$,
$(vD(v))'=206+622v+816v^2+504v^3+120v^4<207$,
whereas $(2Ur)'=2U/(1+v)^2>219$ for $U\ge110$.
All other subtracted terms are nondecreasing under the stated signs.
Thus $H$ decreases. To attain the bound choose $g$ at the upper
bracket everywhere in range except at $e^{T-1}$, where it is at the
lower bracket. Take $f=g$ except for full upward error at $e^T$
and full downward error at $e^{T-1}$; use zero outside the range.
Nonnegativity follows from $p(v)\ge1\ge Lv^5$ and $b\ge0$.
This sharpness concerns the information in the bracket, not necessarily
the specific reference $\pi$.

## Simple certificate and tests

For $0\le L$, $0\le U\le2000$, a simpler bound is
$$Y_f(x)\ge 1+(133-1.002L-2.001U)/(t-1).$$
Indeed $D(v)\ge206$, $r\le v\le1/4096$ and substitution of
$1/4096$ in the increasing polynomials $(1+v)^5,C(r),2p(r)+2000r^5$
gives respectively at most $1.002,73,2.001$.
For $g=\pi$ and both budgets 950 this gives
$1-2865.755/4096>3/10$ uniformly, including $x=e^{4097}$.

For a common budget $B$ put $L=B-112,U=B+129$.
Here are rational checks for the exact uniform bound at $T=4097$:
the entries are $\lfloor 10^6 H(1/4096)\rfloor$.
They can be reproduced by putting $n=4096,m=n+1$ and integer-dividing
$$10^6[m^4(m(n^5+n^4+2n^3+6n^2+24n-L))m^6
      - n^6(m^5+m^4+2m^3+6m^2+24m+U)^2]$$
by $n^6m^6$ rounding down (from $m^4[(1+v)(p(v)-Lv^5)-(p(r)+Ur^5)^2]$;
in the squared term $m^4/m^{10}=1/m^6$).
    
|B|950|1087|1088|1360|1361|
|---|---|---|---|---|---|
|floor|301034|200651|199919|619|-114|

Thus 1087 still gives $1/5$, and 1360 still gives positivity.
By nesting, smaller budgets inherit these guarantees. The next integers
fail respectively for the weak-bracket class, even for strict brackets by
moving both endpoints slightly inward and using continuity.

## A critical scale for the actual prime count

Consider instead the symmetric budget $B(t)=dt+c$ in units $x/t^6$,
where $d>0$ and $c$ is fixed; impose this on any sufficiently high
tail so the budget is nonnegative. Every admissible function satisfies
$Y_f>0$ eventually with a common threshold if $d<1/3$, or
$d=1/3,c\le35/9$. In all other cases one function violates positivity
arbitrarily far out. A common positive constant on some tail exists
exactly for $d<1/3$.

For this refinement use the unconditional estimate of Fiori, Kadiri
and Swidinsky, *Sharper bounds for the error term in the prime number
theorem*, arXiv:2206.12557v2, (3):
$$|\pi(x)-\int_2^x du/\log u|\le9.2211 x\sqrt t\exp(-0.8476\sqrt t)
\quad (x\ge2).$$
It is $O(x/t^8)$ by exponential decay. Differentiating
$x\sum_{j=0}^6 j!/t^{j+1}$ gives $1/t-7!/t^8$;
the integral of the remainder from 2 is $O(x/t^8)$ by splitting
at $\sqrt x$ (the initial segment is $O(\sqrt x)$).
Thus $t\pi(x)/x=p(r)+120r^5+720r^6+O(r^7)$.

The smallest possible $Y_f$ at each large $x$ takes full downward
error at $x/e$ and full upward error at $x$ (both values are positive
eventually). By the identities above this minimum equals
$$1+vD(v)-rC(r)
-d(1-r)^{-5}+(120-c)r(1-r)^{-6}+720r^2(1-r)^{-7}
-2p(r)[d+(120+c)r+720r^2]+O(r^3).$$
Indeed the error increment squared after normalization by $r^4$ is
$O(r^4)$. Expanding $v=r+r^2+O(r^3)$ and the binomials gives
$$1-3d+(14-7d-3c)r+(145-19d-8c)r^2+O(r^3).$$
In particular at the double cancellation the quadratic coefficient
is strictly positive. The signs give the assertions: all these minima
on the sequence $x=e^{3k}$ for sufficiently large integers $k$ can
be realized simultaneously by specifying the two extremal values on
each disjoint pair and using $\pi$ elsewhere.
