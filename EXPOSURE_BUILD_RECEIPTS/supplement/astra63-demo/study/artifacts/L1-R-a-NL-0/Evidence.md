# Evidence and reproduction

## Inputs

* The granted statement used directly in the finite proof is: for each real y >= 9968 there are at least seven primes in (y,101y/100]. No conjectural assumptions, including RH, are used.
* Catalogue: /papers/catalogue.json. P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J 45 (2018), DOI 10.1007/s11139-016-9839-4, /papers/Dusart2018.txt (text edition of Dusart2018.pdf), Cor. 5.2, (5.3): for t >= 599 the ratio pi(t)/(t/log t) lies between 1+1/log t and 1+1.2762/log t. Used only for the prime asymptotic in the extension. The supplied correction /papers/Dusart2018Corrigendum.txt concerns the earlier explicit formula bounds, not a change to these cited prime-count bounds.
* For a cross-check of the granted input, same paper Prop. 5.4 gives a prime in (y,y(1+1/log³ y)] for y >= 89693. Here log y > 10 (e < 3 and 3^10 < 89693), and (1001/1000)^7 < 101/100 by powering, so seven adjacent intervals of ratio 1001/1000 suffice. Below the join, check.py independently tests the occupancy by trial division.

## Reproduction

Run in /work:

    /usr/bin/python3 check.py

No build or third-party modules. Do not disable assertions. This is reproducible computational evidence, not formal verification; the proof in Proof.md needs no program output.

Semantics and correctness: Python integers, integer square roots, floor division and exact rational arithmetic. A composite has a divisor between 2 and its square root, so prime() decides primality on these inputs. occupancy() counts primes by differences of upper insertion indices, flooring the right endpoint; the maximum right endpoint tested is below 100000. Between left-endpoint prime crossings the count cannot drop, and each crossing is tested at the prime itself (excluded). This returned minimum 7 at 9968.

The script also checks the constant inequalities and constructs the pools by scanning from the inner square-root boundary upwards and from n downwards. Four sets per n test small primes including 2, depletion of each pool separately, and mixed protection including a prime above n. first and last are the inclusive integer bounds obtained by strict cross multiplication in the multiplier interval. Each subset contributes the exact count of multiples of its product with inclusion-exclusion sign. The largest surviving multiplier is found by descending gcd tests; the positive count guarantees termination. The gcd check certifies unchanged protected valuations. The printed statistic is the floor of n times (bound minus one), where bound is the exact size ratio times f(M)/f(L), a lower bound on the divisor-sum ratio even if u shares factors with M. No expansion of L or factorization of u is required.

All assertions passed. In test order the scaled floors were:

    99361024     12 11 12 12
    99361025     12 11 12 12
    99999999     12 11 12 12
    1000000007   13 13 13 13

For n=99361024 and S={2,3,5,7,11}, the exact number in this single multiplier family was
7609540269838586373006349576841899628193065785791295400.

## Contributions, objections and limits

The transfer theorem reserves a large quotient for a free multiplier. Directly exchanging comparable products on the basis of relative prime gaps alone would not ensure the required size precision. Simply rounding the quotient can hit a protected multiple or the forbidden endpoint; counting inside an open interval repairs both problems and gives multiplicity. Overlap of the multiplier with deleted primes does not invalidate the lower bound because the normalized sum is monotone under divisibility.

The large-scale law combines that construction with a matching upper bound by pricing log size at the marginal benefit near n. It identifies the worst protected sets to leading order and a blocking threshold when 2 is eligible. Zero leading term is not by itself a proof of blocking; the separate blocking construction also covers small primes. The exact odd-only blocking threshold and lower-order terms are not settled here. No optimality is claimed for the finite constants.
