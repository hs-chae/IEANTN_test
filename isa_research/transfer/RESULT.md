# DeepMind execution and independently derived PrimeCover semantics

The original DeepMind decoder and independent decoder agree with the paired operand
tables for all 41 site words. For each site, the original `Arm64.execInstPure` and the
fresh evaluator agree on the entire projected successor for arbitrary input values,
arbitrary OS/VM types, and the original store-write permission at the single store.
`agree_at` also proves exact preservation of DeepMind status, TPIDR_EL0, FPSR, DIT,
exclusive schedule, OS state, and the whole memory-permission function. General proofs
cover NZCV, instruction fetch, every byte of a store, and output readback.

`original_machine_returns` instantiates original `Arm64.StepsUntil` and the universal
`Arm64.StepReaches`. It requires an original running caller satisfying the given entry
registers/code and the executable/writable spans. It yields the first return and the
454 exact original `Mem.read64` observations. `original_frame` gives the original SP,
SIMD, preserved GPRs, and byte values outside the 454 outputs. `original_checked_returns`
gives checked readability for plain architectural RAM under the caller's read grants.
`concrete_entry`, `concrete_grants`, and `concrete_read` give one fully populated
admissible original state.

`original_prime_cover` shows the 454 original-memory values are strictly increasing
primes. For each real 3273 ≤ x < 89693, a member of that same readback list satisfies
x < p < x + x/125. `concrete_prime_cover` needs no entry or mapping hypotheses and
gives universal original reachability with readable result slots. The finite result
has no analytic hypothesis. `quantitative_from_concrete` gives the historical
surplus for n ≥ 10712529 under the stated `Dusart2018.v1.proposition_5_4` hypothesis.

## Proof inputs and review

The comparison was conducted by Codex fresh_isa_engine after the independent ISA
freeze at fb0e7dc3f362bd81fb86a955e072f81d1dbc93d8. The independent application
freeze is 1fb72b4f, followed by the checked-return addition d3b6527e.
Upstream DeepMind is 72cffaefbd014bdc9dea1765251eb851cf02914a.
The post-freeze comparison also used the historical decoded-instruction table in
`binary_lcm/isa/BinaryLCM/Memory.lean`, then checked every entry against the actual
upstream decoder applied to the independent ELF words. Upstream `ProofLib.BV.Flags`
was rebuilt from the pinned source and used to connect all four subtraction flags.
The numeric consumer is `ISAConsumer.Result` from the integration at 949d7462.
These comparative inputs were never used by the independent model or application.

The 41 rows cover normal execution at the routine's sites. The optional OS metadata
in arbitrary `VmMeta` can implement its own read filter; the checked-read corollary
therefore uses `Unit` metadata, the upstream model's pure architectural RAM.
The verified trace follows from the fresh proof's universally checked path by
instantiating its least-privilege map and proving raw site membership, store-slot
containment, and image preservation on every edge. There is no supplied execution
trace or assumed model-to-model simulation. The original `Step` relation retains
its genuine nondeterministic SVC branch, which is proved unreachable at these sites.
Machine refinement is relative to the two formal model definitions and the listed
EL0 profile. It is not a general hardware or full-ISA refinement audit.

The closed theorem/axiom and external kernel replay results are in `audit.txt`.
The formal comparison reviewer was the transfer agent using Lean 4.34.0-rc2 and
leanchecker. A separate human mathematical or hardware audit is not claimed.

## Reproduce

From this directory, run `./verify.sh` synchronously. It creates an empty temporary
object directory, recompiles the pinned flag proofs and every transfer module, then
runs leanchecker on each resulting module and the upstream flag module. The default
environment uses the coordinator's pinned paths. For another installation set:

- `DM_ROOT` to the upstream `arm64-semantics` directory containing the built
  `Arm64/.lake/build/lib/lean` and the unmodified `ProofLib/BV/Flags.lean` source.
- `FRESH_ROOT` and `FRESH_APP_ROOT` to the two independently built Lean worktrees.
- `CONSUMER_OLEANS` to the directory containing the compiled `ISAConsumer/Result.olean`.
- `LCM_MATH_ENV` to a shell file setting `LEAN_PATH` to the historical math and Mathlib
  dependency roots. All architecture roots take precedence over that search path.

`TRANSFER_OUT` optionally selects another empty temporary output directory. The
wrapper combines sparse module trees there by symlinking the frozen inputs and never
writes into an architecture checkout.
