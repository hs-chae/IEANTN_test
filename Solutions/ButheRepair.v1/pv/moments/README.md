# Source-first prime count and first moment

This component verifies `prime_block_moment.c`, an actual scalar C producer of
prime counts and first moments on a block. It preserves the accepted 12,000-point
`../buthe_theta_cells.c` program unchanged. The new producer deliberately changes
the old prime-power classifier to boolean trial division: test every divisor from
2 while `p <= n/p`, returning zero on a divisor and one otherwise. This algorithm
change is explicit; it is not a claim about an original Büthe implementation.

For `2 <= lo`, `1 <= len <= 1024` and `lo + len <= 10000001`, the return is exactly

    100000000000000 * sum_{0 <= i < len} [Prime(lo+i)]
      + sum_{0 <= i < len, Prime(lo+i)} (lo+i).

The endpoint condition includes the prime test for 10,000,000 in the last block.
The moment is below the packing unit and the full return is below 2^64.
Outside that domain the C source returns UINT64_MAX; no mathematical consumer uses
that rejected branch. The guarded-domain theorem preserves every C guard.

## Proved components

* `ButheMomentSource.lean` connects the exact source bytes to the actual AST using
  the reused independent lexer, grammar and preprocessing correspondence theorem.
  Finite source checks use kernel evaluation, not native execution axioms.
* `ButheMomentExecution.lean` is the existing scalar uint64 interpreter instantiated
  with this actual program. Add/multiply overflow, subtract underflow and zero
  divisors reject. Application proofs discharge all these checks.
* `ButheMomentFuel.lean` proves success monotonicity for all five mutually recursive
  evaluator functions, including lexical blocks, conditionals, loops and calls.
* `ButheMomentRelational.lean` is a proof view over the SAME AST and checked word
  operations. `derivation_adequate` proves that every finite relational derivation
  executes in the original fuel interpreter at sufficiently large fuel. Its
  function rule resolves the actual program table and checks the signature and
  entire body; there is no application-name shortcut.
* `ButheMomentPrimeProof.lean` proves the actual boolean C function correct using
  the separate pure `ButheBooleanPrimeMath.lean` minFac proof. Every loop branch,
  update, return and checked operation is covered.
* `ButheMomentCorrect.lean` proves the complete C block loop, initialization, five
  domain guards, count and sum invariants, return arithmetic and actual function
  call. This is a general theorem over the full supported block domain.
* `ButheMomentSourceAPI.lean` exports `SourceMoments` and `source_moments`. It joins
  exact kernel-only packed numerical facts to actual C derivations and original
  interpreter executions. The exported count/moment facts are recovered through
  source execution correctness, then exact packing division and remainder.
* `ButheMomentTrustAudit.lean` checks the selected API value closure actually uses
  independent syntax, C correctness, prime correctness, original-interpreter
  adequacy and numerical joining. Only propext/Classical.choice/Quot.sound are
  permitted. No native execution axiom, sorry or refuted Büthe theta premise is
  allowed.

The 13,398 packed bank facts are kernel-only numerical verification. They do not
by themselves establish source-first PV. The source-first claim here additionally
uses all the source, checked execution, general correctness and adequacy proofs
above. The actual consumer `../../integration/ThetaBlockSource.lean` composes
these providers with the source-linked endpoint-logarithm API. All105 grid
segments feed `ThetaFinite.lean`, then `ThetaGlobal.lean`; the completed
source-cold application build and final canonical audit consume every13,398
packed fact and every105 all-real segment. The finite theta proof through10⁷
is therefore connected to this actual source program. High-range literature
computations above this cutoff are still explicit external inputs.

## Physical replay

`replay_grid.py --csv FROZEN_BLOCKS.csv --out FRESH_DIRECTORY` compiles the exact
numerical C source at O0/O2/O3 and O2+UBSan, and exhaustively compares all 13,398
returned packed words with the frozen grid. `replay_grid.c` is an external IO
adapter. Compilation renames only the source's demonstration `main`, with
`-Dmain=buthe_original_main`, and links the unchanged numerical functions. The
adapter is not silently included in the proved scalar-C semantics.

The successful original physical receipt is
`/data/ivy-buthe-repair-20261129/finite/moment-physical-v1/RESULT.json`.
It records exact source/harness/script/input/CSV/output/object/binary hashes,
compiler version, all commands, actual times and peak RSS. Every build matched
all 13,398 outputs. Execution times were 7.292/3.993/3.243/4.019 seconds and peak
RSS 1704/1708/1736/3412 KiB respectively. Physical replay supplements the Lean
proof; physical success alone is not accepted as mathematical evidence.

## Reproduction and proof-template reuse

Start with [the full reproduction guide](../../reproduction/README_FULL_REBUILD.md).
The public `reproduce_all_v2.py` master and
`APPLICATION_SOURCE_MAP_FINAL_v1.json` rebuild the entire application from exact
canonical sources, including all105 numerical modules,126 original C trace
modules and18 canonical wrappers. Only the pinned generic Lean/Mathlib libraries
are inherited. No old application olean is accepted as a new source proof.
`RUNTIME_SOURCE_INVENTORY_v1.json` includes the actual source generators,
interpreter template and IO harness. The historical component plans
`finite/moment-api-plan-v1.json` and `signed-foundation-plan-v1.json` remain
receipt locators for the first accepted component runs, rather than prerequisites
for clean reproduction.

`instantiate_proof_view.py` mechanically instantiates the unchanged generic Fuel
and Relational proof template for a second actual program. It substitutes only
module imports and namespace names, refuses existing destinations and emits
source hashes. Every generated proof must be compiled again against that program's
unchanged scalar execution template; the generator is not trusted.

The remaining platform boundary trusts Lean's kernel, the pinned compiler and
core runtime, C compiler correctness for the used uint64 language fragment,
standard integer and IO runtime, OS process/file association, and hardware.
The application model is a checked scalar C subset, not a proof of every C
feature, header implementation, IO harness or physical CPU. There are no
application-correctness axioms or successful-output assumptions.
