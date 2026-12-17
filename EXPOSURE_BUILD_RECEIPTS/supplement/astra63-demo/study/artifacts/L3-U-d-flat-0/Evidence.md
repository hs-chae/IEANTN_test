# Quantitative lcm comparison

**Complete.** The requested theorem is global `deliver` in `/work/Answer.lean`.
SHA-256: `dc0b662ae5d5680ca15d7adf0ebaec2eba2801a5517112d0b44256358e2066d0`.

## Reproduction and result

In the supplied environment with offline Mathlib already on LEAN_PATH:

```sh
cd /work
export LEAN_PATH=/work:$LEAN_PATH
lean --version
lean Answer.lean
```

I ran this on the final single-file source after removing the development
helper module and its olean. No local imports or /network build needed.
Lean 4.34.0-rc2 (x86_64-unknown-linux-gnu, commit
6a10ac8c22beadecabdbb0919c2b50214762f91d, Release) exited 0.
The final command in the source, `#print axioms deliver`, reported:

```text
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only standard Lean foundations; no RH, QRH, prime-gap premise, extra
axioms, placeholders or native decision procedure.

## Source and changes

* The first 505 lines are a modified excerpt of Terence Tao's
  `/network/Solutions/Lcm.v2/LcmDev.lean` (IEANTN contributors, Apache 2.0;
  source SHA-256 `8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`).
  The original attribution and upstream history are retained; LICENSE
  is copied from /network/LICENSE. The original header describes the
  full upstream file, not the scope of this excerpt. I kept the elementary
  Criterion, witness construction, lcm, valuation, size and normalized
  divisor-sum arguments. I dropped the node import, directly imported
  Mathlib.NumberTheory.ArithmeticFunction.Misc, omitted the unweighted
  not-highly-abundant conclusions and all subsequent developments, and
  closed the namespace. Exact excerpt check:
  
  ```sh
  cd /work
  {
    echo '-- Modified for this assignment: unconditional Criterion excerpt only.'
    sed -n '1,23p' /network/Solutions/Lcm.v2/LcmDev.lean
    echo 'import Mathlib.NumberTheory.ArithmeticFunction.Misc'
    sed -n '24p;26,378p;430,554p' /network/Solutions/Lcm.v2/LcmDev.lean
    echo 'end LcmDev'
  } | diff - <(head -505 Answer.lean)
  ```
* I also read the v2 Solution.lean bridge and
  /network/IEANTN/Nodes/Lcm/v2/Conclusions.lean for definitional
  compatibility and imports. Neither is imported. No external papers
  or numerical inputs were used.
* The extension after the excerpt adds Criterion.unchanged,
  Criterion.weighted and the requested deliver. The weighted comparison
  adapts the approach and some positivity/inversion steps of the omitted
  Criterion.not_highlyAbundant_1 and _2 (lines 379–429), replacing the
  contradiction argument by a direct strict inequality. L is definitionally
  Nat.lcmUpto and σ is sigma 1.

## Derivation and proof issues

Write L = lcm(1,…,n), P = ∏pᵢ, Q = ∏qᵢ, D = L/Q, t = ⌊Q/(4P)⌋.
Since a = 1+g/n ≥ 1, the hypothesis implies the original Criterion
inequality, in particular Q > 4P. The qᵢ divide L with exponent one, so
D is integral. Use **M = 4PtD**. The remainder Q−4Pt is positive
(a pᵢ cannot divide Q) and less than 4P. Thus 0 < M < L and
0 < R = 1−4P/Q < M/L. For each fixed prime s, neither Q nor 4Pt is
divisible by s. Additivity of factorization on nonzero products gives
vₛ(M) = vₛ(D) = vₛ(L). No coprimality of t with D is required.

For F(x) = σ(x)/x, write B = ∏(1+1/qᵢ) and
C = ∏(1+1/(pᵢ(pᵢ+1))) · (1+3/(8n)). The substantial local estimates
are the reused σnorm_ln_eq and σnorm_M_ge_σnorm_L'_mul:
F(L) = F(D)B and F(M) ≥ F(D)C. In the Euler product for F, the
exponent at each pᵢ rises from one to at least two. At 2, starting at
k = ⌊log₂ n⌋, two new terms add 3/(4·2ᵏ) to a geometric sum below 2,
giving relative gain at least 3/(8n). Other exponents cannot decrease
from D to M.

The delicate point is that aB ≤ CR need not be strict. Keeping the
weight inside the normalized estimate and using the strict remainder
bound only at the end gives
aF(L) ≤ F(D)CR ≤ F(M)R < F(M)M/L = σ(M)/L.
Lean handles the last comparison using positivity of F(M) and division
by positive L; the inverse size estimate is converted using lt_inv_comm₀
and normalization of casts through products.

## Attempts and remaining work

The original unweighted conclusion alone would lose both the gain and
control of the witness, so it was not used as a black box. A lookup for
Mathlib's Chebyshev.lean at the compiled search path failed (no source
there); the supplied imports and definitional equality sufficed. The
two-file development compiled, as did the standalone version. The initial excerpt check listed the imports in the wrong order; corrected and rechecked. There
were no failed Lean proof checks or outstanding proof obligations.
