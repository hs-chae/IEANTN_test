# Source-first finite ψ output in a complete θ transfer

The four new modules consume the existing actual C program's proved finite
output. They preserve the strongest existing first-block correction used in
this comparison, including the seventh-root term and the exact lower-scale θ
difference. They prove a pointwise gain, not an optimality claim.

For every real x between 10¹⁰ and 12000³, define

```
M(c,x) = √x + x^(1/3) − 0.81x^(1/4) − cx^(1/6)
         + x^(1/7) − 0.94x^(1/14)
         + θ(x^(1/5)) − θ(x^(1/6)).
```

The verified finite computation replaces c=0.81 by c=0.8033. The resulting
complete correction satisfies M(0.8033,x) ≤ ψ(x)−θ(x), and

```
M(0.8033,x) − M(0.81,x) = 0.0067x^(1/6) > 0.
```

Combining this with the unchanged main ψ bound gives an actual stronger
directional θ estimate. The final file also uses the actual signed Büthe
Table1 row on 2·10¹⁰ ≤ x ≤ 4·10¹⁰. The same source inputs and all first-block
terms occur on both sides of the comparison. A globally strongest published
θ bound is not established here.

The finite ψ provider is
`RHFrontier.FinitePsiEndpointPV.source_first_psi_08033`, imported from
`../pv/lean/FinitePsiSourceFinal.lean`. Its actual C source is
`../pv/finite_psi_endpoints.c`, SHA-256
`aaad77bdcd7ffc22460f84e1345f8aa21caa2e285c4169919ad7f0bb14ea1bcf`.
The source/AST correspondence, checked execution, prime-power and logarithm
arithmetic, actual returned status, and all-real finite bound are connected
in that existing 28-module source-first proof. The new proof-value audits
check that this provider is actually consumed by the θ theorems.

The remaining published hypotheses are Büthe's Eq.(6.2), restricted to child
arguments between 100 and 5·10¹⁰, and Theorem2 Eq.(1.5), restricted to arguments
between 11 and 10¹⁹. The Table1 consumer additionally uses its actual published
table. These statements remain named literature inputs. The independently
refuted all-real 1.95 θ premise is absent. Neither RH nor QRH is added.

`FINITE_PSI_THETA_SOURCES.json` pins all six canonical definition files and
four new mathematical files, their imports and all 31 checked roots. It also
pins the existing 28-module ψ manifest, giving 38 application modules in total.
No random seed is needed; all computations and proofs are deterministic.

## Reproduce from a clean environment

Use Linux with Python3, `/usr/bin/time`, GCC/UBSan, and the exact pinned Lean
4.34.0-rc2 toolchain. The generic bootstrap pins Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6` and its seven dependencies; it does
not import a prior IEANTN application object bank. From the repository root:

```sh
python3 Solutions/RH080Next.v1/reproduction/bootstrap_context.py \
  --fetch --workspace /fresh/theta-generic \
  --output /fresh/theta-generic-context.json
```

The workspace and output must be fresh and outside the mathematical checkout.
Supply `--compiler /exact/toolchain/bin/lean` to the bootstrap if Elan cannot
locate that exact toolchain. First validate every source pin:

```sh
python3 Solutions/RHFrontier.v1/pnt/reproduce_finite_psi_theta.py \
  --context /fresh/theta-generic-context.json \
  --out /fresh/theta-preflight --preflight-only
```

Run the complete computation and proof pipeline inside the existing owned
300 GiB, no-swap resource supervisor described in the project's reproduction
guide. Check available RAM and disk separately before admission. The existing
C execution proof previously used approximately 191 GiB peak compiler RSS;
there is no 4 GiB restriction.

```sh
python3 Solutions/RHFrontier.v1/pnt/reproduce_finite_psi_theta.py \
  --context /fresh/theta-generic-context.json \
  --out /fresh/theta-source-cold
```

This regenerates and compares the actual C front end, compiles and runs the C
source in all four original modes, checks its entire 28-module source-first
proof, and then freshly compiles the six canonical plus four mathematical
modules. It verifies all 31 new standard-axiom roots and the source-consumption
audits. The atomic `RESULT.json` records exact commands, source/object hashes,
elapsed time, compiler peak RSS and disk usage. The external supervisor
records whole-process resource use and OOM counters. A missing instantaneous
cgroup peak is reported as unavailable, never replaced by a sampled maximum.

## Explicit source-associated replay

To avoid repeating the expensive already accepted C execution proof, a
separate mode verifies all 28 source/object associations from an accepted
source-cold ψ run, then compiles all ten extension modules freshly:

```sh
python3 Solutions/RHFrontier.v1/pnt/reproduce_finite_psi_theta.py \
  --context /fresh/theta-generic-context.json \
  --accepted-psi /accepted/psi-source-cold \
  --out /fresh/theta-associated
```

This mode was actually executed and passed. Its receipt explicitly says
`full_38_module_source_cold_this_invocation: false`; it is not represented as
a fresh combined replay. The original 28-module prefix had separately passed
its complete source-cold replay. Normal, `-O`, and `-OO` preflights passed, and
all three modes rejected an actual duplicate-key acceptance-receipt mutation.

Only the pinned Lean foundational axioms are used by the selected roots:
`propext`, `Classical.choice`, and `Quot.sound`. No `native_decide`, new axiom,
or `sorry` remains in their theorem closures. Generic compiler, runtime,
OS/API and hardware correctness remain trusted as in the existing source-first
model; this does not prove GCC or physical hardware correct. The scope is
syntactic/model/execution/mathematical correspondence for the fixed source,
not arbitrary C programs or arbitrary grid sizes.

No large new numerical datasets are generated by the extension. Preserve the
small accepted source, proofs, receipts, manifests and hashes. Remove only
verified-regenerable experiment-owned temporary data after checking the
reproduction; do not delete original source papers or accepted evidence.
