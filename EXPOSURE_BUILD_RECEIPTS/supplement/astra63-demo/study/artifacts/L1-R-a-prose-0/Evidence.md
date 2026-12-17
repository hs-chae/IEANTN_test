# Evidence and scope

* Proof.md gives the transfer theorem, four parameter choices, and a uniform asymptotic optimum with a minimax consequence. These are derivations here, not a literature priority claim. RH plays no role.
* Finite input: the supplied unconditional statement for every real y >= 9968, seven distinct primes in (y,1.01y]. The sieve and analytic join behind that statement were not reverified or used separately.
* Asymptotics only: /papers/Dusart2018.txt, SHA256 dc61670cb096a3185156a1e906376479c883765990c1a88979c88496053f1d15, lines 948–977 (Theorem 4.2, k=2, coefficient 3.965, threshold 2), as cited in the proof, for counts in fixed dilates and a shrinking relative interval at n. The correction in /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5, not a replacement statement of this row. No conditional estimates used.

## Reproduction

Run without optimization (assertions required):

    cd /work
    /usr/bin/python3 check.py

Tested with Python 3.10.12. No dependencies or build. The first loop uses arbitrary precision integers and rational arithmetic. For reuse pass integral K,T,s,a,b and positive Fraction objects r,delta to transfer; it returns H, the raw gain g before T and delta corrections, C, and the real multiplicity bound at T. These are direct finite sums and products from the proof, not numerical approximations. For s=4,30,60,80 the floors of 1000C were 36057,21944,7550,144; all table assertions passed. Preliminary floating-point parameter searches were exploratory only.

The second loop of experiments represents m implicitly, without storing L. Trial division through the integer square root detects compositeness since a nontrivial factor pair has a member at most that large. Scanning in order skips S. Starting t at floor((Q-1)/P) enforces strictness even at integral ratios; downward search halts by the proved count. Range checks ensure the selected primes have exponent one and the multiplier is admissible. The exact lower ratio R omits any extra normalized divisor sum from t. Floors of n(R-1) obtained:

* n=99361024, S={3,5,7,11}: 59.
* Same n, S={9973,10007,99361001,99361007}: 58.
* n=99361025, S={2,3,5,1000000007}: 59.

This is ordinary computational evidence, not formal verification or a source-to-formal link. The mathematical proof supplies the universal quantifiers.

## Objections and limitations

Two primes just above the square root already multiply to more than a single removable prime. A nearly balanced exchange can also leave too little room to round while avoiding S. The construction reserves extra removals and counts an entire interval of multipliers. Requiring the multiplier to be prime or coprime to all exchange primes is unnecessary: monotonicity under divisibility handles even reintroduced factors. Charging the worst interval endpoint to every prime wastes gain; the indexed bounds charge by rank. No optimality of the finite constants is claimed. At the zero of the asymptotic profile the sign and smaller-order optimum are not determined here.
