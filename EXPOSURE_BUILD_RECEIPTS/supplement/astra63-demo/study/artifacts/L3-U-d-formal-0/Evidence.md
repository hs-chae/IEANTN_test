# Quantitative LCM stability: complete

## Reproduction

In the supplied offline environment (Lean 4.34.0-rc2, commit
6a10ac8c22beadecabdbb0919c2b50214762f91d, with the supplied Mathlib on LEAN_PATH):

```sh
cd /work
export LEAN_PATH=/work:$LEAN_PATH
rm -f Answer.olean
lean --version
lean -o Answer.olean Answer.lean
sha256sum Answer.lean
```

The final single-file build succeeded. The last command in the Lean file is
`#print axioms deliver`. Output:

```
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Answer.lean SHA-256: 76a2156ed547994ee3979457a693e6a9ba0399b782390d004455bd66df42edce.
There are no local module dependencies. All non-Mathlib proof source is in
Answer.lean. No conditional number theory inputs, proof holes or additional axioms.

## Sources and changes

I consulted the offline network guide and index and the header and statement
of IEANTN/Nodes/Lcm/v1/Conclusions.lean. The proof source used was
`/network/Solutions/Lcm.v1/LcmDev.lean` (Terence Tao, IEANTN contributors,
Apache 2.0, SHA-256
400ca88a1deda5b3db8da9e4abdc970ae491477cbf41d71d3947a5c85e280ab5).
LICENSE copied from /network/LICENSE. The upstream attribution and revision
are in the header. No external checkout or paper was used.

Specifically, Answer.lean takes lines 1–9 of that file, adds a modification
notice and the Mathlib arithmetic function Misc import, then takes lines
20–21, 24–35, 40–41, 46–341, 346–375 and 428–550 (one-based, inclusive)
and closes LcmDev. This retains the finite Criterion, its arithmetic and
normalized sigma bounds; neither node imports nor the later prime-existence
and asymptotic arguments are needed. The excerpt was recompiled from source.
The remainder is the stability extension: preserve, gain (adapting the
comparison in the source's not_highlyAbundant_1 and not_highlyAbundant_2,
lines 377–427, to an arbitrary multiplier and direct strict conclusion),
and the exact deliver theorem. The original non-abundance conclusion alone
would not give either the requested gain or control over the witness.

## Derivation and implementation points

Write L = lcmUpto n, P = ∏ pᵢ, Q = ∏ qᵢ, a = 1 + g/n, and
R = 1 − 4P/Q. Since a ≥ 1, the given inequality implies the weaker
Criterion inequality. Its positive left side forces R > 0. The distinct
qᵢ divide L with exponent one. Put B = L/Q and write Q = 4Pk + r
by Euclidean division. Then k > 0 and 0 < r < 4P: zero remainder
would force p₂ to divide Q, impossible. The witness is M = 4PkB.
Thus 0 < M < L and M/L = 1 − r/Q > R. For every specified s,
neither Q nor 4Pk is divisible by s, so both exponents equal that of B.
In Lean this uses factorization_mul for nonzero factors, not coprimality
of B and the new multiplier.

For F(x) = σ(x)/x, the exact loss on removing Q is
F(L) = F(B) ∏(1 + 1/qᵢ). In B the pᵢ still have exponent one
(their squares exceed n). Raising each exponent to at least two gives
a factor at least 1 + 1/(pᵢ(pᵢ+1)) in the reciprocal geometric sum.
At 2, with e = floor(log₂ n), the two extra terms sum to
3/(4·2^e), and the old sum is at most 2, giving a factor at least
1 + 3/(8n). Other local factors do not decrease, even if k shares
primes with B. These are the key imported-by-source estimates
σnorm_ln_eq and σnorm_M_ge_σnorm_L'_mul.

Multiplying the full hypothesis by F(B) now gives
a F(L) ≤ F(M) R < F(M) M/L. The strict step uses positivity of F(M)
and the strict remainder bound, so equality in the hypothesis is allowed.
Canceling L yields the claim. The source's L and σ agree definitionally
with Nat.lcmUpto and sigma 1. Nat.cast_prod aligns the two product
conventions in the inverse ratio comparison.

## Development issues and remaining work

An exploratory check for Nat.factorization_mul_apply failed; I used
Nat.factorization_mul and Finsupp.add_apply instead. The first gain proof
passed positivity to div_mul_cancel₀, which expects nonzeroness; changing
hm to hm.ne' fixed the elaboration error. After testing with a separate
core module, I inlined the needed source and rebuilt without its object.
No proof obligations remain.
