# Protected changes of a least common multiple

Write $L_n=\operatorname{lcm}(1,\ldots,n)$, $\sigma(M)=\sum_{d\mid M}d$
and $\tau(M)=\sum_{d\mid M}1$ for positive integers. We use as given
the unconditional input that every real $y\ge11562$ admits at least
nine primes in $(y,1.01y]$. No other prime distribution result is needed.

**Results.** For every integer $n\ge11562^2$, take $M=L_n$.
For an arbitrary set $S$ of at most $h$ primes (even 2 is allowed),
there are at least $n^j$ distinct positive integers $m<M$ such that
$$
v_s(m)=v_s(M)\quad(s\in S),\qquad
\sigma(m)>(1+c/n)\sigma(M),\qquad \tau(m)>u\tau(M),
$$
with either row:
$$
\begin{array}{c|rrr}
h&j&c&u\\\hline
9&8&33&16\\
108&5&1/2&11/10
\end{array}
$$
In particular the first row applies to six odd primes.
Both results persist for **every** positive integer $M$ having exponent
one at every prime in $(\sqrt n,n]$, regardless of all other exponents.
This includes $L_n$ since each such prime occurs but its square exceeds $n$.

## Transfer theorem

Suppose there are at least $K$ primes in $(y,ry]$ for all real $y\ge T$,
where $K$ is a positive integer, $r>1$, $T\ge 1$. Choose positive integers
$a,b$, a nonnegative integer $t$, and a real $\delta>0$. Put
$$
\begin{aligned}
h&=Kt,&D&=K(2a-b),&
H&=K[a(t+a)+b(t+b)],\\
G&=K\sum_{i=t+1}^{t+b}\frac1{r^i(r^i+1/T)},&
B&=K\sum_{i=t+1}^{t+a}r^i,&F&=B+\delta,\\
C&=G-F-GF/T^2,& U&=(3/2)^{Kb}2^{-Ka}.
\end{aligned}
$$
Require $r^{2t+a+b}\le T$, $F<T^2$, $C>0$.
Let $x=\sqrt n\ge T$ and take $M,S$ as above with $|S|\le h$.
Then the number of positive $m<M$ preserving the indicated valuations with
$\sigma(m)>(1+C/n)\sigma(M)$ and $\tau(m)\ge U\tau(M)$ is at least
$$
\frac{\delta x^{D-2}}{(h+1)r^H}-2^h. \tag{1}
$$
Thus for a nonnegative integer $j$, it suffices for multiplicity $n^j$
that $D\ge 2+2j$ and
$$
\delta T^{D-2} \ge (h+1)r^H(T^{2j}+2^h). \tag{2}
$$
Indeed the left side grows at least as fast as the right on replacing $T$
by $x\ge T$, by comparing powers.

**Prime selection.** Take $K$ distinct primes from each band
$$
(n/r^i,n/r^{i-1}]\quad(1\le i\le t+a)
$$
and likewise from each band
$$
(xr^{i-1},xr^i]\quad(1\le i\le t+b).
$$
This is possible since $n/r^{t+a}\ge xr^{t+b}\ge T$.
All bands are disjoint and contained in $(x,n]$.
In each list delete members of $S$, keeping the first $Ka$ survivors in
the first list (set $P$), and the first $Kb$ in the second (set $Q$),
in order of increasing band index. Through band $t+k$ there were at
least $Kk$ survivors, so block $k$ of $K$ retained primes lies in bands
of index at most $t+k$. Consequently
$$
\sum_{p\in P}1/p\le B/n,\qquad
\sum_{q\in Q}\frac1{q(q+1)}\ge G/n,\qquad
R:=\frac{\prod_{p\in P}p}{\prod_{q\in Q}q}\ge x^D/r^H.
$$
For the second estimate use $q+1\le x(r^{t+k}+1/T)$ in block $k$;
the third uses just the two outermost bounds.

**Filling the remaining ratio.** Put $A=M/R$, an integer obtained by
deleting the primes in $P$ and squaring those in $Q$ in the factorization of $M$.
Use all integers $z$ in
$$
[(1-\delta/n)R,R)
$$
not divisible by any member of $S$. They are positive since $F<T^2$.
They yield distinct $m=Az<M$ preserving the protected valuations.
In a half-open interval of length $w$ the number of multiples of a positive
integer $d$ differs from $w/d$ by at most one, by subtracting ceilings.
Expanding the product of indicators $\prod_{s\in S}(1-\mathbf1_{s\mid z})$
and using distinct primality gives at least
$w\prod_{s\in S}(1-1/s)-2^{|S|}$ eligible integers. The $i$-th smallest
prime of $S$ is at least $i+1$, so the product is at least $1/(h+1)$ by
telescoping. With $w=\delta R/n$ this proves the count (1).

**Divisor comparisons.** Both $f(M)=\sigma(M)/M=\sum_{d\mid M}1/d$
and $\tau(M)$ are nondecreasing under divisibility. Their prime-power
factors multiply by unique factorization of divisors. Thus
$$
\frac{f(m)}{f(M)}\ge\frac{f(A)}{f(M)}
=\prod_{p\in P}(1+1/p)^{-1}
\prod_{q\in Q}\left(1+\frac1{q(q+1)}\right).
$$
The second product is at least $1+G/n$ by expansion. The first is
strictly greater than $1-B/n$: each factor exceeds $1-1/p$, and
$\prod(1-u_i)\ge1-\sum u_i$ for $0\le u_i\le1$ by induction.
Since $m/M\ge1-\delta/n$, it follows that
$$
\frac{\sigma(m)}{\sigma(M)}>(1-F/n)(1+G/n)\ge 1+C/n.
$$
Also $\tau(m)/\tau(M)\ge\tau(A)/\tau(M)=U$, as claimed.
No coprimality of $z$ with $A$ or the exchanged primes was assumed.

## Numerical verification

Use $K=9$, $T=11562$, $r=101/100$, $\delta=1/2$. The following
rational bounds suffice, in the same order as the results:
$$
\begin{array}{ccc|rr|cc|c}
t&a&b&D&H&G&B&\text{upper bound for }r^H\\\hline
1&13&23&27&6606&(161.19,162)&(126,126.79)&4\cdot10^{28}\\
12&7&12&18&3789&(74.90,75)&(73,73.89)&3\cdot10^{16}
\end{array}
$$
Here are exact arithmetic instructions to reproduce the bounds:
start $v=1$, sums zero; for $i=1,\ldots,t+b$ replace $v$ by $101v/100$,
and if $i>t$ add $9T/[v(Tv+1)]$ to the gain sum and, if also $i\le t+a$,
$9v$ to the loss sum. Compare by cross multiplication; for the last column
compare $101^H$ with the displayed bound times $100^H$.
In both cases $2t+a+b\le43$ and $101^{43}<2\cdot100^{43}$.
We have $F<128$, $GF/T^2<1/1000$, hence $C>33$ and $C>1/2$ respectively.
For (2) use $2^h<T^{2j}$ and
$T^{D-2-2j}>4(h+1)r^H$ (the exponents on the left are 9 and 6).
Finally $3^{207}>16\cdot 2^{324}$ and
$10\cdot 3^{108}>11\cdot 2^{171}$ give the asserted strict divisor counts.
