# Stability of the strong Ramanujan difference

All statements are unconditional. Write t=log x,
$S(x)=x\sum_{j=0}^4 j!/t^{j+1}$, $E(x)=x/t^6$ and
$Y_f(x)=(ex f(x/e)/t-f(x)^2)/E(x)/x$.

**Endpoint theorem.** Suppose $A>0$, $L\ge206$, $U\ge0$, and the
nonnegative function f satisfies
$S-L E\le f\le S+U E$ for all real arguments at least $e^A$.
Put
$$
D_L(w)=(L-206)w+(5L-311)w^2+(10L-272)w^3+
(10L-126)w^4+(5L-24)w^5+Lw^6,
$$
$$
Q_U(z)=(72+2U)z+(132+2U)z^2+(288+4U)z^3+
(576+12U)z^4+48Uz^5+U^2z^6 .
$$
Then for every $x\ge e^{A+1}$,
$$
Y_f(x)\ge 1-D_L(1/A)-Q_U(1/(A+1)).
$$
This is best possible from the closed bounds alone if $S(e^A)\ge L E(e^A)$.

Indeed $x/e\ge e^A$. Substitute the lower bound at $x/e$ and the upper
bound at x (squaring preserves the latter comparison). With $w=1/(t-1)$
and $z=1/t$ the resulting lower estimate is
$$
\sum_{j=0}^4 j! t^5 w^{j+1}-Lw(1+w)^5
-t^4(1+z+2z^2+6z^3+24z^4+Uz^5)^2.
$$
In the sum expand $t^5=((t-1)+1)^5$; the terms with nonnegative powers
of $t-1$ combine to $t^4+2t^3+5t^2+16t+65$, and the rest are
$206w+311w^2+272w^3+126w^4+24w^5$. The subtracted square with
its factor is $t^4+2t^3+5t^2+16t+64+Q_U(z)$.
Thus the estimate equals $1-D_L(w)-Q_U(z)$.
Both losses have nonnegative coefficients, proving the claim by
$0<w\le1/A$, $0<z\le1/(A+1)$. For equality take S on the range
except use the lower endpoint value at $e^A$ and upper at $e^{A+1}$;
extend by zero below. This sharpness is not asserted for a fixed centre.

**Prime application.** Use the stipulated unconditional bracket
$S-166E<\pi<S+406E$ on $x\ge e^{3400}$ (given consequence of Fiori,
Kadiri and Swidinsky, arXiv:2206.12557v2, (3)).
For $|f-\pi|\le B E$ there, use $L=166+B$, $U=406+B$ for $B\ge40$
(or enlarge B to 40). In particular at B=550 the conclusion is greater
than $1/5$, including at $e^{3401}$.

In detail, let C(B) be the endpoint formula here. These integer checks
give the stronger conclusion $Y_f>0.26618$ at budget 550 and locate
two cutoffs:
$$
\begin{array}{c|rr}
 B &\multicolumn{2}{c}{\text{strict bounds on }10^5 C(B)}\\
550&26618&26619\\
624&20085&20086\\
625&19997&19998\\
851&46&47\\
852&-42&-41
\end{array}
$$
For reproduction, with $a=3400$, $h=a+1$, and $d_i,q_i$ the displayed
coefficients in ascending degree starting at 1, compare
$$
10^5\left((ah)^6-\sum_{i=1}^6(d_i h^6 a^{6-i}+q_i a^6 h^{6-i})\right)
$$
to the table limits times $(ah)^6$. C decreases strictly by its coefficients.
Thus 624 and 851 are the largest integer budgets certified respectively
for $1/5$ and for a positive uniform bound by this bracket method.
Even requiring a strict centre bracket cannot repair the next integers
for arbitrary centres: at the two evaluation points take the centre
arbitrarily close to the lower and upper bracket edges respectively,
elsewhere S, and perturb down and up by the full budgets at those points.
The values stay positive since $S/E\ge3400^5$ there, and the scores
approach C by continuity in the two values.

**Further consequence: transition for actual primes.** Consider instead
a budget $(bt+c)E(x)$ on any fixed sufficiently large tail, with b,c
fixed real and the budget eventually nonnegative. Then a uniform positive
constant lower bound on some tail is possible exactly when $b<1/3$.
At $b=1/3$, eventual strict positivity for every admissible f holds
exactly when $c\le35/9$, including equality.

Indeed, here we use Fiori, Kadiri and Swidinsky, *Sharper bounds for
the error term in the prime number theorem*, arXiv:2206.12557v2,
(3) directly: for $x\ge2$,
$$
|\pi(x)-\int_2^x du/\log u|
\le 9.2211 x\sqrt t\exp(-0.8476\sqrt t).
$$
The exponential beats every inverse power of t (use the exponential
series). Consequently
$$
\pi(x)=\frac xt\left(\sum_{j=0}^6 j!t^{-j}+O(t^{-7})\right):
$$
the derivative of the finite main term is $1/t-7!/t^8$, and the integral
of $(\log u)^{-8}$ from 2 to x is $O(\sqrt x+x/t^8)$ by splitting at
$\sqrt x$.

For large t the lower perturbed value is positive. The pointwise minimum
M(t) of $Y_f(e^t)$ therefore uses full downward perturbation at $e^{t-1}$
and full upward at $e^t$. Put
$a_j^\pm=j!\pm(b\mathbf1_{j=4}+c\mathbf1_{j=5})$. Expanding gives
$$
M(t)=\sum_{n=0}^6 t^{4-n}
\sum_{j=0}^n\left[\binom nj a_j^- -a_j^+ a_{n-j}^+\right]+O(t^{-3})
=1-3b+\frac{14-7b-3c}{t}+\frac{145-19b-8c}{t^2}+O(t^{-3}).
$$
Indeed the shifted j-term after removing $t^4$ is
$a_j^- t^{-j}(1-1/t)^{-j-1}$, giving the binomial coefficient by
multiplication of geometric series; the square gives the convolution.
At the double cancellation the second-order coefficient is $968/9>0$.
The signs prove the assertions, since one function can realize the
minima simultaneously at all sufficiently large even integer t
(the pairs are disjoint; set f equal to $\pi$ elsewhere).
No RH input is needed.
