# Evidence for deliver

**Complete.** The exact theorem is at line 556 of `/work/Answer.lean`. No RH, prime-gap hypothesis, or analytic estimate for the distribution of primes is used. The triples and the numerical comparison are already inputs.

## Rebuild and check

Using the supplied offline Mathlib and its dependencies on the original LEAN_PATH, from scratch (no local oleans required):

```sh
cd /work
export LEAN_PATH=/work:$LEAN_PATH
lean --version
lean Answer.lean
```

Final run: exit 0. Output:

```
Lean (version 4.34.0-rc2, x86_64-unknown-linux-gnu, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d, Release)
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The last line comes from `#print axioms deliver` in the file. These are standard Lean axioms. There is no placeholder, added axiom, native decision procedure or unsafe proof. The file imports only Mathlib.NumberTheory.Chebyshev, Mathlib.Analysis.Complex.ExponentialBounds and Mathlib.NumberTheory.ArithmeticFunction.Misc.

## Source record

All non-Mathlib development is included directly in Answer.lean. Source for the exchange construction and estimates: Terence Tao, IEANTN contributors, `/network/Solutions/Lcm.v2/LcmDev.lean` (Apache 2.0; original header and upstream provenance retained, `/network/LICENSE` copied to `/work/LICENSE`). The final file uses the following original lines verbatim, in order (inclusive, one-based):

* 1–24; in place of 25, import ArithmeticFunction.Misc directly and mark the excerpt as modified.
* 26–31, 34–37, 42–43, 48–343, 348–377, 430–551. Close the namespace explicitly.

This omits surplus whitespace, HighlyAbundant, Ln_div_M_gt, the original non-abundance conclusions and all threshold/prime-gap and later material. No retained proof body was modified. I consulted the library guide, the v2 Solution bridge and v2 Conclusions for context, definitions and imports; no other library source was copied. No external papers were needed. From line 491 the new section proves `Criterion.unchanged`, `Criterion.gain` and the requested `deliver`. The comparison uses the same normalization and inverse-size conversion as the original non-abundance argument, but proves the scaled strict bound for the explicit witness instead of contradicting high abundance.

SHA-256:

```
8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e  /network/Solutions/Lcm.v2/LcmDev.lean
2a76e6fa845ae725005cd40915392f13bac2408fdcfaa3e6cd92ed64c6f284bf  LICENSE
5cc9613d1be1f20ffc94018ec773c0f5736f6b7e34af9a6bd522d5650012d7c9  Answer.lean
```

## Derivation and difficult steps

Write P and Q for the products of the p and q triples, L for lcmUpto n, and t = 1 + g/n. Since t ≥ 1, weakening the hypothesis gives exactly the comparison needed to build the original Criterion. Its positive left side gives 4P < Q. Set B = L/Q and write Q = 4Pa + r by natural division. Here B is integral since the q's are distinct primes below n. We have a > 0 and 0 < r < 4P: zero remainder would make a p divide Q. Thus the witness M = 4PaB satisfies

    0 < M < L,    M/L = 1 - r/Q > R := 1 - 4P/Q > 0.

For s in S, primality and the exclusions imply s divides neither 4Pa nor Q. Additivity of factorization on nonzero products gives v_s(M) = v_s(B) = v_s(L); no coprimality of B with 4Pa is required.

Let F(x) = σ(x)/x, D = ∏(1+1/qᵢ), and A = ∏(1+1/(pᵢ(pᵢ+1))) · (1+3/(8n)). The core estimates are F(L) = F(B)D and F(M) ≥ F(B)A. Indeed each of the six primes has exponent one in L since its square exceeds n. Removing Q deletes exactly its three factors. Increasing each p exponent from one to at least two gives the displayed local gain. At 2, the exponent k in B satisfies 2^k ≤ n. Two more powers add 3/(4·2^k) to the geometric sum, whose initial value is at most 2. This gives at least the stated relative increment 3/(8n). All other local factors are nondecreasing, even if a has shared prime factors.

The old qualitative conclusion alone would lose both the multiplier and the witness. The new proof keeps the **original** tD ≤ AR for the comparison:

    t F(L) = F(B) tD ≤ F(B) A R ≤ F(M) R < F(M) M/L.

Strictness follows from F(M) > 0 and the remainder bound; multiplying by L finishes. In Lean, the size lemma is in reciprocal form, so gain aligns the casts on products, uses positivity to reverse the inverse inequality, then clears only the positive denominators. L and Nat.lcmUpto are definitionally equal.

## Attempts and remaining work

I checked the Mathlib signatures and first built the excerpt as a separate local module, then checked the new proofs against it. Both builds succeeded. I inlined the excerpt and removed unused declarations for the final standalone check above. No failed Lean proof attempts or unresolved subgoals remain.
