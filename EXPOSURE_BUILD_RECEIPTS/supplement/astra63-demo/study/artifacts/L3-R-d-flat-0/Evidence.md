# Quantitative LCM divisor sum: evidence

**Complete.** The root declaration `deliver` in /work/Answer.lean (line 566)
has the requested statement. No RH or prime-gap theorem is used. The primes
and their numerical comparison are already hypotheses. No proof gaps remain.

## Build and checks

Lean 4.34.0-rc2, x86_64-unknown-linux-gnu, commit
6a10ac8c22beadecabdbb0919c2b50214762f91d. From scratch with the supplied
prebuilt Mathlib and its dependencies on LEAN_PATH:

```sh
set -e
cd /work
export LEAN_PATH=/work:$LEAN_PATH
rm -f Answer.olean
lean --version
lean -o Answer.olean Answer.lean
printf 'import Answer\n#check deliver\n#print axioms deliver\n' | lean --stdin
```

I ran the clean build and reimport check successfully. The file itself also
ends with `#print axioms deliver`. Both checks printed:

```
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are standard Lean foundations. No sorry, new axioms, native_decide,
or unsafe proof shortcuts. The final Answer.lean SHA-256 is
`022a4666d66539d1eab6b697a5fdfacaefffb9557ead867504b164c85347ff07`.

## Provenance and changes

All non-Mathlib proof source needed is in Answer.lean. Its imports are
Mathlib.NumberTheory.Chebyshev, Mathlib.Analysis.Complex.ExponentialBounds,
and Mathlib.NumberTheory.ArithmeticFunction.Misc.

* I searched the assigned /network tree for lcmUpto, consulted GUIDE.md
  and the Lcm.v2 conclusions and solution. The proof source reused is
  /network/Solutions/Lcm.v2/LcmDev.lean, Terence Tao, IEANTN contributors,
  Apache 2.0 (SHA-256
  `8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`).
  I retained its attribution and historical edit notes and copied
  /network/LICENSE to /work/LICENSE. No external paper or repository was used.
* Answer.lean lines 8–498 are the following excerpt, reproducible by:
  ```sh
  sed -n '1,37p;42,343p;348,377p;430,551p' /network/Solutions/Lcm.v2/LcmDev.lean |
    sed 's/^import IEANTN.*/import Mathlib.NumberTheory.ArithmeticFunction.Misc/'
  ```
  This replaces the conclusions import by its relevant Mathlib import.
  The excerpt retains the criterion, construction, valuation estimates, size
  bounds, and normalized divisor sum lemmas. It omits HighlyAbundant, the
  redundant lower bound on L/M, the non-abundance application, and all
  threshold and later material.
* I added the initial change notice, closed LcmDev, and wrote the subsequent
  quantitative and fixed-exponent application. In particular, `gain` uses
  the normalized estimates underlying the source's not_highlyAbundant_1 and
  not_highlyAbundant_2, but directly proves a strict comparison with a real
  multiplier instead of contradicting high abundance. `preserved` handles
  each protected prime. The theorem statement is from the assignment.

## Derivation and proof engineering

Write L = lcm(1,...,n), P and Q for the p and q products, t = 1+g/n,
R = 1-4P/Q, and F(x) = sigma(x)/x. Since t ≥ 1, dropping it on the left
gives the weaker comparison needed to build a Criterion. In particular R > 0.
Set B = L/Q, a = floor(Q/(4P)), and M = 4PaB. The Lean fields L', m, M
are respectively B, a, and the **witness** M. We have Q dividing L and
a ≥ 1. The remainder r = Q-4Pa satisfies 0 < r < 4P: if it vanished,
p(2) would divide a product of larger primes. Thus R < M/L = 1-r/Q < 1.
For each protected s, neither Q nor 4Pa is divisible by s, so both L and M
have exactly the s-exponent of B, by factorization of nonzero products.

Each q occurs exactly once in L because it exceeds sqrt(n), giving
F(L) = F(B) times the product of (1+1/q). Each p has exponent one in B
and at least two in M, giving a local F-ratio at least 1+1/(p(p+1)).
At 2 the exponent k in B satisfies 2^k ≤ n; adding two powers adds
3/2^(k+2) to a geometric sum bounded by 2, giving ratio at least 1+3/(8n).
Other local ratios are at least one since B divides M. The excerpt's
`σnorm_M_ge_σnorm_L'_mul` combines these estimates, including extra factors
from a without assuming coprimality. Using the **original** h now yields

    t F(L) ≤ F(M) R < F(M) M/L = sigma(M)/L.

Strictness uses F(M) > 0 and the strict remainder bound, not strictness of h.
Multiplication by L gives the result.

The main interface issues were retaining t when instantiating the weaker
criterion, converting casts of products by Finset.prod_natCast, and inverting
the L/M bound with both positivity proofs. The upstream non-abundance
conclusion alone would lose the quantitative margin and the witness.
A text search for a separate lcmUpto definition did not locate it; Lean's
`#print Nat.lcmUpto` showed that it is definitionally the excerpt's L.
I first compiled the excerpt as a temporary Criterion module and tested
the application against it, then combined them and removed the temporary
files before rebuilding. No failed Lean proof attempts required workarounds.
