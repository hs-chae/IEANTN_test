# FP correspondence and numerical readback

The frozen four-operation binary64 engine and finite comparison now refine a 2019 Arm real-arithmetic specialization at FPCR=0. Every reached arithmetic operand and result in all three fixed non-folded workloads satisfies the explicit restricted domain. Scalar FFTW and strict ν have first-hit theorems. The vectorized FFTW theorem covers the post-memset numerical body. The proofs replace arithmetic and compare in the transition. Integer execution, register/memory representation, raw ELF association, decoder adequacy and the wider ASL conformance theorem have separate obligations.

## Mathematical and machine endpoints

| Application | New theorem | Observations and numerical result |
|---|---|---|
| strict FKS2 ν | `Nu.firstReturn`, `Nu.readback`, `Nu.strictNuError`, `Nu.actual_thresholds` | 12,245 instructions, LR 0x430010, D0 = 0x3ea54461706c938b, FPSR = 16. The exact decoded rational is within 10⁻¹⁵ of the named real quantity. It implies 6.3376 × 10⁻⁷ < ν ≤ 6.339 × 10⁻⁷. |
| scalar FFTW | `FFT.scalarBody`, `Process.firstWrite`, `Process.writeArgumentsAtFirst`, `FFTError.processResult`, `FFTError.scalarPolynomial` | 5,395-step routine and 10,814-step process path, stopping before executing SVC. First write is prepared with fd 1, 136 bytes, all 17 coefficient words, FPSR = 16. Each decoded word lies within 10⁻⁹ of its exact autocorrelation. The degree-16 polynomial certificate consumes those enclosures. |
| vectorized FFTW | `FFT.vectorBody`, `FFTError.vectorResult`, `FFTError.vectorPolynomial` | 4,959 instructions from 0x2109a0 to 0x210c1c. Both lanes use the Arm helper; accumulating IXC in lane order equals the frozen combined update for every initial FPSR. D0 and 16 stack words feed the same coefficient and polynomial statements. |

Every name in the table is under `SemanticFP`. First-hit uniqueness quantifies over arbitrary proofs of paths from the existing fixed concrete caller. The target registers and buffers are read from the terminal state. No normalizing a host Float, native test execution, constant-folded program, or independently proved polynomial root supplies their values. The compiler project's two mathematical dependencies are vendored with byte-level provenance in [numerics](numerics/README.md).

## Structural evidence

* `normalized_leading` identifies the exponent computed by the frozen log₂ ratio normalizer with `Int.log 2` on positive exact rational magnitude. `normalization_terminates` and `normalization_unique` cover the successive multiply-by-two and divide-by-two Arm loops.
* `round_eq_reference` and `round_eq_real` quantify over either sign, every integer exponent and every exact natural fraction with nonzero denominator. They preserve normalized binade, floor and half-ulp tie, fraction and exponent field, carry into the adjacent exponent, and IXC. The reference uses mathematical floor and rationals or reals. The implementation shifts integers, divides and uses a remainder.
* `unpack_eq_reference`, `operate_eq_reference`, and `compare_eq_reference` cover arbitrary input bit patterns, signed zero, cancellation, all four operations and the NZCV comparison result. For an out-of-fragment case the partial oracle rejects it. This gives no architectural result for a rejected case.
* `Guard.source_parses` checks all 14 outer FPAdd, FPSub, FPMul and FPDiv guard statements against the archived ASL. `Guard.selection` proves ordered branch selection for any Boolean environment. Its finite specialization and the parsed signed-real assignment or FPRound call feed `Arm.sourceBinary`. All three workload transitions use that operator.
* `admissible` specifies input classes, a nonzero divisor, pre-round exponent bounds and absence of overflow upon a rounding carry, using the independent rational semantics. `Path` carries this proof for each reached FP instruction at each active lane. `FFT.step_correct` and `Nu.step_correct` prove the lift for arbitrary inputs to the corresponding frozen step. The fixed initial configurations are discharged by the existing kernel-checked raw-table traces.
* `Arm.imm8_all` checks all 256 immediate expansions using concatenated fields. `Arm.cond_of_success` covers the strict support for NZCV-based selection. `Arm.default_controls` decodes FPCR 0. `Arm.ix_disabled_sticky` preserves every unmodified sticky status bit for every old FPSR. NaNs, infinities, subnormal operands, subnormal unrounded results, overflow, division by zero, other rounding modes, enabled traps, FP-access traps, FZ and DN variants lie outside the represented transitions. Their absence from the fixed reference paths follows from successful unpack, the exact range invariant and the fixed enabled-access environment.

The authority is the SHA-256-pinned A64 v8.6 2019-12 distribution, plus reviewed transcription of its selected rules and the exact rational-to-real embedding. The complete ASL0 source-to-rule derivation and general architecture execution remain open. The source adapter passes the original tie-even decision, arithmetic statements and ordered outer guards to restricted Lean parsers. The proof kernels check the parsed structures. The structural real-rounding proof still relies on reviewed translations of the remaining normalization, rounding, packing and status effects. FP word provenance, 12 instruction XMLs and 17 helper entries are recorded in [arm-source.json](arm-source.json). The full archive remains outside Git. The cited target arithmetic includes neither NaN processing nor trapped outcomes; the independently grounded specialization explicitly removes them under the fixed-path invariant.

## Reproduction

From this directory, run

```sh
python3 replay.py --archive /path/to/A64_ISA_xml_v86A-2019-12.tar.gz \
  --packages /path/to/pinned/.lake/packages --out /tmp/fp-closure-proof --negative
```

The [replay record](evidence/replay.json) identifies the proof commit, source archive, cold source builds and shallow-clone checks. The [kernel audit](evidence/kernel-audit.txt) lists 13 axiom results and the declaration-value paths from all three end-user roots. The [negative controls](evidence/negative-controls.txt) preserve the failing goals for edits to the raw Arm tie bit, the FPSub signed-zero guard, and the frozen integer tie rule.

Passing `--baseline` with a previous independent ISA replay directory reuses the frozen workload proof objects. Omitting it rebuilds them from checkout. Both modes always compile task-owned proofs and the numerical proof dependencies and audit the actual application roots. The compiler-research branch and its object cache are unnecessary. Auditor identities: closure_fp authored and compiled this lane; the parent orchestrator and its independent reviewer maintain the separate integrated review record.
