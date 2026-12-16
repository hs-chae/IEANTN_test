# Finite prime-counting input

Open the [replacement argument](../REPORT.html#finite-transfer) for the two formula checks and the derivation that the report uses. The original source is [Büthe, arXiv 1511.02032v2](https://arxiv.org/pdf/1511.02032v2), pages 2 and 15–17. The three Chebyshev estimates in Theorem 2, equations (1.5) through (1.7), remain published inputs, including their finite arithmetic and zero computations. The argument derives the required consequences on the part of the range actually used. It bypasses (6.14) and the sign in Lemma 3.

Use the Python 3.11 standard library in this directory. No downloads, floating-point estimates, external inputs or randomness are used by this calculation.

~~~bash
python3 -IB verify.py --show
python3 -IB verify.py
python3 -IB -O verify.py
python3 -IB -OO verify.py
~~~

The first command regenerates all data. The other commands recompute the enclosures and compare to result.json. Values for bounds on real numbers in that file are integer numerators in units of the reciprocal of the recorded scale. The two pairs are strict enclosures.

A separate reader first derived the repair using an allowance of 40 and a numerical calculation of the exponential integral. Our final implementation integrates an exponential polynomial with an explicit remainder and uses an allowance of 34. It was run after the independent assessments. No reviewer vote is assigned to the new implementation. This is a written argument with ordinary rational computation, outside the experimental scores and outside the theorem graph.
