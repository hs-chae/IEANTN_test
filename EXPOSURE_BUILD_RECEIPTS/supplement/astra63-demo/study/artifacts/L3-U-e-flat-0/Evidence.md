# Quantitative stability of the divisor sum

**Complete.** Answer.lean contains the requested statement verbatim and proves it
at the root name `deliver`. No extra hypotheses or gaps. No conditional analytic
number theory, axioms added by the solution, sorry, native_decide or unsafe shortcuts.
The file imports only Mathlib.NumberTheory.Chebyshev and
Mathlib.Analysis.Complex.ExponentialBounds.

## Reproduction

From the supplied offline environment with Mathlib on LEAN_PATH (Lean
4.34.0-rc2, commit 6a10ac8c22beadecabdbb0919c2b8f6e8f5fe):

```sh
cd /work
export LEAN_PATH=/work:$LEAN_PATH
rm -f Answer.olean
lean -o Answer.olean Answer.lean > Build.log 2>&1 && cat Build.log
lean --stdin <<'LEAN'
import Answer
#check deliver
#print axioms deliver
LEAN
```

The clean compilation and reimport succeeded. The entire build log is:

```
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This also came back from the reimport, where the type was checked again.
Answer.lean SHA-256:
`86aba4cd5ec32f9159060ae17349cc4112b3c0d42ed6d8b8a011ab38d9274f06`.

## Source use

All non-Mathlib proof dependencies are included as Lean source in Answer.lean.
The mathematical source reused was Terence Tao's
`/network/Solutions/Lcm.v2/LcmDev.lean`, SHA-256
`8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`.
The original header including upstream provenance is retained;
LICENSE is copied from /network/LICENSE. After a new modification notice,
the excerpt is exactly the concatenation produced by:

```sh
sed -n '1,24p;26,37p;42,343p;348,377p;430,551p' /network/Solutions/Lcm.v2/LcmDev.lean
```

This omits the IEANTN import, HighlyAbundant definition and endgame,
Ln_div_M_gt, and all the later threshold and prime-gap work. I closed the
namespace and added the new argument starting at the marker on line 500.
The ratio inversion and product comparison in Criterion.gain adapt ideas
from the omitted not_highlyAbundant_1 and not_highlyAbundant_2 (lines 379–427).
Criterion.fixed_val, the multiplier conclusion and the assembly into deliver
are for this assignment. No separate library build is needed. I also inspected
the offline guide and node statements (Lcm.v2 and v5) for orientation; no
results from those statements were assumed. No papers used.

## Derivation and proof engineering

Write P and Q for the products of the p's and q's, L for lcmUpto n,
D=L/Q, t=⌊Q/(4P)⌋ and M=4PtD. The hypotheses imply the weaker
Criterion by dropping the multiplier a=1+g/n ≥ 1. In particular Q>4P.
The q's occur just once in L, and Q=4Pt+r with 0<r<4P: a zero
remainder would force p₂ to divide one of the distinct larger primes.
Thus 0<M<L and R=1−4P/Q < M/L. For every specified prime s, both
Q and 4Pt are prime to s. Additivity of factorization for nonzero
products gives v_s(L)=v_s(D)=v_s(M), even if s already divides D.

Set F(x)=σ(x)/x. The main reused estimate is
Criterion.σnorm_M_ge_σnorm_L'_mul. In the Euler product for F, all
local terms are nondecreasing with exponent. Each p goes from exponent
1 to at least 2, gaining a factor 1+1/(p(p+1)). At 2 the exponent
k=floor(log₂ n) increases by at least two: the two added terms sum
to 3/(4·2^k), and the old sum is at most 2, so the relative increment
is at least 3/(8n). Write B for the product of these four lower
bounds on the gain factors. Thus F(M) ≥ F(D)B. Removing the q's gives
F(L)=F(D)∏(1+1/q). Keeping the original stronger inequality yields

    a F(L) ≤ F(D) B R ≤ F(M) R < F(M) M/L.

The strict step uses positivity of F(M) and the strict rounding bound;
it does not require strictness in h. Multiplying by L proves the claim.

The main interface difficulty was that non-high-abundance alone gives
neither a quantitative gain nor control of the witness. I used the
intermediate construction and estimates instead, keeping the natural
products cast to reals consistent via prod_natCast and using
lt_inv_comm₀ to recover the strict bound on M/L. L and Nat.lcmUpto
are definitionally equal, as are the two divisor-sum definitions.
I first compiled an extracted Base module and checked the new proof
against it, then trimmed and inlined the extraction and rebuilt without
that temporary module. No Lean proof attempt failed in these builds.
No unresolved steps remain.
