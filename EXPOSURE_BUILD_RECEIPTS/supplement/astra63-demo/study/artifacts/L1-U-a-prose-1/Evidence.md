# Scope and reproducibility

* Proof.md uses the problem's occupancy grant verbatim (every real
  y >= 9968, seven distinct primes in (y,1.01y]). No independent
  sieve or reconstruction of the join with Proposition 5.4 is required
  or claimed. This is the only outside input to the finite result.
* For the asymptotic extension only, /papers/Dusart2018.txt
  (edition /papers/Dusart2018.pdf; DOI 10.1007/s11139-016-9839-4),
  Corollary 5.2 (5.3), gives pi(x)/(x/log x) between 1+1/log x and
  1+1.2762/log x for x >= 599. Only convergence to 1 is used.
  This is unconditional. The separate /papers/Dusart2018Corrigendum.txt
  concerns typos in a psi estimate, not a change to (5.3).
* Contributions here are the parameter transfer with counted fillers,
  its explicit specialization and the matching price bound and construction
  for a uniform asymptotic and worst protected sets. No priority claim.
  A tight product match without slack could leave no acceptable integer
  filler. Surplus deleted factors pay for both rounding and exclusion;
  in the asymptotic construction their extra cost is lower order.
  Treating the filler as coprime to the exchange would be unjustified;
  only monotonicity of sigma(d)/d under divisibility is used.

Run in the supplied environment:

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Transfer.lean
    /usr/bin/python3 check.py

Lean 4.34.0-rc2 checked block_bound (abstract multiplication and
linearization of the rule, given the product inequality) and linear_tail
(strict last numerical comparison with the benchmark parameters).
Both #print axioms: [propext, Classical.choice, Quot.sound].
A combined numerical specialization with large powers hit a heartbeat
limit; the lemmas were separated. Instantiation uses d=1/n, l=1.063/n,
g=0.88/n, r=20, a=32; d+r*l=22.26/n < 1.
No formalization of prime selection, arithmetic functions, counting
or asymptotics is claimed.

check.py uses exact rational operations and assertions (do not optimize
them away). It checks the fixed rational inequalities and tests four
compressed witnesses, with n respectively 99361024 (twice), 99361025,
1000000000. Trial division through the integer square root is sufficient
since every composite has a factor in that range. The two scans are
strictly monotone and skip protected edge primes; the assertions verify
band membership, availability and size. P,Q encode the exchange, and
starting at floor((P-1)/Q) and decrementing skips exactly the forbidden
multiples until an allowed t is found. The script checks the interval by
cross multiplication. Its ratio omits any additional normalized gain
from t and is therefore a certified mathematical lower bound under
ordinary computational trust, not necessarily the actual ratio. Observed
floors of 1000*n*(ratio-1), in order: 10427, 10827, 10938, 11643.
These are tests, not an exhaustive verification or a source-level
formal verification. Neither program is needed for the paper proof.
No benchmark case remains open; (1) gives only first-order behavior
when the displayed limiting constant vanishes.
