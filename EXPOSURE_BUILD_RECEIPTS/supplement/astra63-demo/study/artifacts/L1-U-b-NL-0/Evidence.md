# Evidence and scope

The benchmark uses only the supplied unconditional statement for every real y >= 9968: at least seven distinct primes in (y,1.01y]. The stated sieve/analytic provenance is not an additional assumption and was not reverified. No zero hypothesis is used.

For the growing-set extension only: /papers/catalogue.json and /papers/Dusart2018.txt (published version, DOI 10.1007/s11139-016-9839-4), Corollary 5.3 (5.5), lower pi bound for x >= 5393, upper for x > exp(1.112). Both are used only from 5393. /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5, not a replacement of (5.5). This is published-theorem reliance, not an audit of its proof.

Contributions here: the two-window transfer and its explicit multiplicity, numerical rule, benchmark and growing-protection specialization. A size-matched two-for-one swap alone gives no control of rounding at the 1/n scale. Extra removals make the remaining quotient large; the 10:6 ratio retains positive net gain. Coprimality with D cannot be presumed for the multiplier; divisibility monotonicity suffices. Simply rounding down could violate protected valuations, hence the inclusion-exclusion blocks. The n^4 benchmark count uses h <= 4, not the weaker six-protection estimate.

Reproduce from /work:

    bash build.sh
    /usr/bin/python3 test.py

Lean 4.34.0-rc2 with supplied Mathlib: Gain.lean compiled, #print axioms exchange reported [propext, Classical.choice, Quot.sound]. This proves the real finite-product gain lemma, not the entire number theory. In the proof use prime sets underlying P,Q; u(p)=p²+p, v(r)=r, g=1/(nA²+Ax+1), l=B/n, w=1-d/n, Lean c=paper c/n. The conclusion bounds the retained fraction times the normalized divisor-sum ratio. Prime selection, divisor identities, multiplier counting, specialization and applications are proved on paper.

test.py is illustrative exact arithmetic, not source verification or needed to infer any universal bound. It enumerates the first 60 and last 36 eligible primes in the windows (integer comparisons, trial division through integer square root), then descends from ceil(X)-1 to the first allowed k. It checks the size interval and the exact lower bound k/X times the two normalized products by rational arithmetic. Output columns: n, P extremes, Q extremes, k, floor of n times (lower bound minus one). All assertions passed; final columns 20, 20, 23 respectively for the two threshold tests and n=10000000001. Includes small protected primes, window exclusions, 2 and a prime above n. No construction of the huge expanded L is necessary.

No outstanding benchmark gap; optimal constants and full formalization are not claimed.
