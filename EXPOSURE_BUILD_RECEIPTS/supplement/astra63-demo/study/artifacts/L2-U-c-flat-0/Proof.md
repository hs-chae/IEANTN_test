# Divisor sums below an LCM with frozen prime exponents

Write \(L=\operatorname{lcm}(1,\ldots,n)\), \(x=\sqrt n\), and call a positive integer admissible if its prime exponents agree with those of \(L\) on a given finite set \(S\) of primes. We allow 2 in \(S\).

**Result.** Under the granted occupancy hypothesis (at least nine primes in
\((y,1.01y]\) for every real \(y\ge11562\)), for every integer
\(n\ge11562^2\) and \(|S|\le6\), there are **more than \(n^3/800\)**
admissible \(m<L\) satisfying
\[
 \sigma(m)>(1+7/n)\sigma(L).
\]
We also determine the sharp leading term of the worst-case optimal log gain at the scale \(|S|=O(x/\log n)\).

## Exchange and rounding

All logs are natural. Set \(F(d)=\sigma(d)/d\). Unique factorization and summing reciprocal divisors give
\(F(d)=\prod_p F_p(v_p(d))\), where \(F_p(e)=\sum_{j=0}^e p^{-j}\).
Thus \(F\) cannot decrease on taking multiples. In \(L\) the exponent is the largest \(e\ge0\) with \(p^e\le n\).

Take disjoint sets of primes \(P,Q\subset(x,n]\) avoiding \(S\), with products \(A,B\), respectively. Put \(H=B/A\). For \(0<z<1\) use all integers
\[
 (1-z)H<t<H
\]
divisible by no member of \(S\). Their number is at least
\[
 \frac{zH}{h+1}-2^h,\qquad |S|\le h
\]
for an integer \(h\ge0\): the count of multiples of any positive integer \(d\) in the open interval differs from \(zH/d\) by at most one (scale by \(d\) and round the endpoints). Inclusion-exclusion gives density \(\prod_{s\in S}(1-1/s)\ge1/(h+1)\), since the \(i\)-th smallest prime in the set is at least \(i+1\).

Each such \(t\) gives a distinct admissible integer \(m=(L/B)At\) with \(1-z<m/L<1\). The primes exchanged all start at exponent one. Raising \(p\) to exponent two multiplies \(F\) by \(1+1/(p^2+p)\); deleting \(q\) divides it by \(1+1/q\). Since the last multiplication by \(t\) can only help \(F\),
\[
 \log\frac{\sigma(m)}{\sigma(L)}
 >-\frac{z}{1-z}+\sum_{p\in P}\frac1{p^2+p+1}
       -\sum_{q\in Q}\frac1q .                                      \tag{1}
\]
Here we used \(u/(1+u)\le\log(1+u)\le u\) for \(u>-1\), by integration. There is no need for \(t\) to avoid \(P\) or \(Q\).

## Parameter rule

Suppose there are at least \(K\) primes in every \((y,ry]\) for \(y\ge T\), with \(r>1,T\ge1\). Choose positive integers \(a,b,i,j\) and bounds \(R\ge r^i,D\ge r^j\) such that
\[
 iK\ge a+h,\quad jK\ge b+h,\quad x\ge T,\quad RD<x .
\]
The \(i\) consecutive geometric intervals starting at \(x\) supply \(a\) unprotected primes in \((x,Rx]\), and the \(j\) ending at \(n\) supply \(b\) in \((n/D,n]\); these ranges are disjoint. Use these sets as \(P,Q\). For \(0<w<n\), take \(z=w/n\). Since
\(H\ge n^{b-a/2}/(R^aD^b)\), there are at least
\[
 \frac{w n^{b-a/2-1}}{(h+1)R^aD^b}-2^h
\]
distinct admissible \(m<L\) with
\[
 \frac{\sigma(m)}{\sigma(L)}>1+\frac cn,\qquad
 c=\frac{a}{R^2+R/x+1/n}-bD-\frac{w}{1-w/n}.
\]
This follows from (1) and \(\exp u\ge1+u\).

For the stated result take \(h=6,a=30,b=19,i=4,j=3,R=1.05,D=1.04,w=1/10\).
Indeed \(1.01^4<1.05,\ 1.01^3<1.04,\ R^{30}D^{19}<10\)
(by integer powers), and \(RD<2\). Then \(c>30/1.11-19(1.04)-0.11>7\), and the count exceeds \(n^3/700-64>n^3/800\).

## Sharp asymptotic protection law

For integer \(h\ge0\), let
\[
 G(n,h)=\min_{|S|\le h}\ \max_{\substack{m<L\\m\ {\rm admissible}}}
                 \log\frac{\sigma(m)}{\sigma(L)}.
\]
Take \(h=h(n)\) with \(h/(x/\log n)\to\alpha\in[0,\infty)\).
For all sufficiently large \(n\) the maxima are nonempty as shown below, and only finitely many relevant primes occur (all at most \(L\)). Then
\[
 \lim_{n\to\infty} x\log n\, G(n,h)
 =\int_{\min(1+\alpha/2,\sqrt2)}^{\sqrt2}(2/u^2-1)\,du.               \tag{2}
\]
In particular the constant for fixed protection is \(3-2\sqrt2\), and protection of about \(2(\sqrt2-1)x/\log n\) primes can suppress this entire leading term.

We use only the unconditional prime number theorem \(\pi(y)\sim y/\log y\) here (for instance P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Cor. 5.2, (5.3), using both bounds for \(y\ge599\)). Write \(M=x/\log n\), \(I=(x,\sqrt2 x]\). For fixed \(1\le u<v\le\sqrt2\) the number of primes in \((ux,vx]\) divided by \(M\) tends to \(2(v-u)\). Thus for any continuous weight \(f(p/x)\) on this range, the sum over primes in \(I\) after dropping the first \(h\) (or all if fewer), divided by \(M\), tends to
\(2\int_{\min(1+\alpha/2,\sqrt2)}^{\sqrt2} f(u)\,du\).
Indeed replacing the dropped segment by the primes up to the indicated scaled cutoff changes \(o(M)\) terms by the count limit, and upper and lower step sums give the integral.

**Lower bound.** Fix \(0<\epsilon<1/2\). Take all unprotected primes of \(I\) as \(P\), of size \(a=O(M)\). Take
\(b=\lceil a/2+\epsilon M\rceil\) unprotected primes in \(((1-\epsilon)n,n]\) as \(Q\); the prime number theorem gives \(\sim\epsilon n/\log n\) primes there before protection. These sets meet the exchange conditions for large \(n\), even allowing \(P\) empty. Uniformly,
\[
 \log H\ge(b-a/2)\log n+b\log(1-\epsilon)-a\log\sqrt2
 \ge \epsilon M\log n-O_\epsilon(M).
\]
Hence with \(z=1/n\) the rounding count is positive since \(h=O(M)\). Multiplying (1) by \(n/M=x\log n\), we obtain at least
\[
 \frac1M\sum_{p\in P}\left((p/x)^{-2}-\frac12\right)
 -\frac{\epsilon}{1-\epsilon}\left(1+\frac a{2M}\right)-o(1).
\]
Indeed \(n/(p^2+p+1)=(p/x)^{-2}+O(1/x)\). The nonnegative decreasing weight makes the sum smallest when the first \(h\) primes in \(I\) are protected, truncating if necessary. The weighted limit and then \(\epsilon\downarrow0\) give the claimed lower bound.

**Upper bound.** Protect exactly that initial segment. Charge each unit of log size at rate
\(\lambda=(1-1/n)/(n\log n)\).
Deleting one exponent step at \(p\le n\), from \(k\ge1\) at or below its initial exponent, loses in \(\log F\) at least
\[
 -\log(1-p^{-k}/F_p(k))\ge (1-1/p)/n\ge\lambda\log p.
\]
The last inequality follows since \((1-1/u)/\log u\) decreases for \(u>1\) by \(\log u\le u-1\).
For \(m<L\) the deleted log size exceeds the added log size. Also \(\log(m/L)<0\). Consequently the log gain is at most the sum over unprotected upward steps (from the initial exponents onward) of
\((p^{-k}-\lambda\log p)_+\), where \(k\) is the new exponent and \(v_+=\max(v,0)\): each log increment of \(F\) is at most \(p^{-k}\).

For \(p\le n^{1/3}\) the whole upward tail per prime is at most \(2/n\), since the first new power exceeds \(n\). For \(p>n^{1/3}\) all steps with \(k\ge3\) together cost at most \(\sum_{j>n^{1/3}}2j^{-3}=O(n^{-2/3})\) by integral comparison. Both contributions are \(o(M/n)\). For \(p>n\), even \(1/p\le\lambda\log p\) for large \(n\): at \(n+1\) this follows from \(\log(1+1/n)\ge1/(n+1)\) and \(n-1\ge\log n\), and the sides vary oppositely.
Thus only \(x<p\le n,\ k=2\) remains. For \(p\ge\sqrt2 x\) the charge is at least \(1/(2n)\) for large \(n\), since \((1-1/n)(1+\log 2/\log n)\ge1\). On \(I\) the positive part multiplied by \(n\) equals
\((p/x)^{-2}-1/2+O(1/\log n)\) uniformly by the Lipschitz property of positive part. The weighted limit now gives the matching upper bound, proving (2).

## Optional check of the granted input

For \(y\ge89693\), Dusart (same article, Prop. 5.4) gives a prime in
\((y,y(1+1/\log^3 y)]\). Since \(e^{10}<3^{10}<89693\) and
\(1.001^9<1.01\), apply this on nine successive intervals of ratio 1.001.
For real \(11562\le y\le100000\) it suffices to check each integer floor \(k\), since the left exclusion is unchanged and the right endpoint only increases from \(1.01k\). Here is the complete finite computation in pseudocode (inclusive ranges):
    
    mark[0..101000] := false for 0,1 and true elsewhere
    for d = 2..317:
        if mark[d]:
            for j = d*d, d*d+d, ... <= 101000: mark[j] := false
    C[0] := 0
    for j = 1..101000: C[j] := C[j-1] + int(mark[j])
    return min((C[floor(101*k/100)] - C[k], k) for k = 11562..100000)

The lexicographic result is \((9,11562)\). Only composites are erased in the loop, and each composite is erased by its least prime factor, at most \(\lfloor\sqrt{101000}\rfloor=317\).
