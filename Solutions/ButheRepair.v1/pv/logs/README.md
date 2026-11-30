# Source-first endpoint logarithms

The actual program `endpoint_log_lower.c` computes a lower fixed-point logarithm
for every integer 2 ≤ n ≤ 10,000,000. Its `anchor_atanh_lower` and
`anchor_log_lower` bodies are byte-identical to the frozen 12,000-cutoff theta
program. The separate wrapper rejects other inputs with `UINT64_MAX`; its
nullary demonstration and `printf` main use n = 10,000,000.

This is a replacement computation from this project, not recovered Büthe code.
The original 2018 high-range zero-sum programs and tables remain a separate task.

## What is proved

The source program uses the unchanged fourteen-term integer algorithm. If its
returned word is A, the formal result is

    A / 10⁹ ≤ log n ≤ (A + 1536) / 10⁹.

Binary scaling uses at most 23 levels. Each of the 23 constant-log contributions
and the final mantissa contribution has an error allowance of at most 64 units,
so the total allowance is 24 · 64 = 1536. The older 896-unit proof covered only
n ≤ 16383; it is excluded from this new theorem's dependency closure.

The proof chain is actual source bytes → independently specified supported
syntax and AST → ordinary statement/expression derivations → the unchanged
fuel interpreter → the exact `Model.logLower` word → the real logarithm bound.
It includes every multiplication, addition, division, subtraction, variable
initialization, scope update, loop iteration, function call, and return needed
by the helpers and guarded wrapper. Word-operation checks establish the absence
of overflow/underflow and division by zero within the supported input domain.
The source generator and its parser are untrusted candidate producers; Lean's
independent grammar checks the generated AST against the embedded actual bytes.

`ButheLogSourceAPI` exports namespace `ButheRepair.LogPV.SourceAPI`:

```lean
source_log_word_of_eq (n word : Nat) (hn : 2 ≤ n) (hN : n ≤ 10000000)
  (hword : RHFrontier.FinitePsiPV.Model.logLower n = word) : SourceLogWord n word
```

`SourceLogWord` has `.lower` and `.upper` fields for mathematical consumers,
`.sourceExecution` for the actual endpoint function's interpreter execution,
`.sourceSyntax` for source correspondence, and `.sourceMain` for the actual
nullary call/printf host path. The source proof is consumed by the exported API,
not merely imported next to an unrelated numerical statement.

`ButheLogTrustAudit` checks six roots, fourteen required dependency edges,
standard axioms only, and exclusion of native execution axioms, `sorry`, the
refuted theta input, and the older narrow-range log theorem.

## Reproduce from clean application state

Use x86-64 Linux, a C11 compiler, Python 3, Git, and the exact Lean binary and
library revisions in `dependencies.json`. No random seed is used. The C compiler
is recorded by executable hash and version; this study used GCC 11. The Lean
compiler is Lean 4.34.0-rc2, commit
`6a10ac8c22beadecabdbb0919c2b50214762f91d`. Mathlib is pinned to
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6`.

Create a clean Mathlib checkout and obtain its ordinary library cache using
its pinned Lake manifest:

```sh
git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
git -C "$MATHLIB" checkout 71a80585ee495fc24472fd0eaffc89d94e4fd8d6
cd "$MATHLIB"
lake exe cache get
cd "$REPOSITORY"
```

Set `MATHLIB` to that checkout,
`LEAN` to the exact compiler binary, `REPOSITORY` to this repository, and choose
fresh absolute paths for `CONTEXT` and `WORKSPACE`. These variables must refer to
experiment-owned outputs or the intended read-only dependencies.

```sh
python3 Solutions/ButheRepair.v1/pv/logs/make_context.py \
  --mathlib "$MATHLIB" --compiler "$LEAN" --output "$CONTEXT"
python3 Solutions/ButheRepair.v1/pv/logs/reproduce_logs.py \
  --repository "$REPOSITORY" --context "$CONTEXT" --workspace "$WORKSPACE"
```

The context maker checks every pinned generic Git revision, absence of tracked
source changes, and the exact Lean executable/version. It does not include
application object paths. The reproduction script then:

1. Checks helper-byte reuse and exact equality between actual C bytes and the
   formal embedded source.
2. Compiles an executable and shared library and executes eleven valid inputs
   and four invalid inputs, including 16384 and the final endpoint 10⁷.
3. Checks the executable's actual stdout against the function result, separately
   from its process exit status.
4. Generates new example theorems from the actual C outputs, then kernel-proves
   each exact word and its source-linked logarithm enclosure.
5. Rebuilds the complete 23-module application/source closure and dependency
   audit from source, using only the pinned generic library caches.
6. Publishes `RESULT.json` atomically only after all checks pass.

The evidence directory includes `C_EXECUTION.json`, exact commands, compiler
version, source/object/binary/log hashes, generated numerical examples, proof
objects, and per-module execution times and peak process RSS. The main's actual
demonstration output in this study is `16118095404` followed by LF; its equality
to the formal source-linked word is independently kernel proved.

Use the campaign resource guard for runs with a 64 GiB memory cap, no swap,
CPUs 36–39, and a fresh bounded workspace. These runs need roughly 7 GiB peak
process RSS; the generic library cache is shared read-only. A cgroup's sampled
memory charge is reported separately from exact per-process peak RSS when the
kernel does not expose an exact group peak.

Both scripts are checked through their actual CLIs under normal Python, `-O`,
and `-OO`. Acceptance uses explicit checks, never `assert`. The full numerical
outputs, source-linked examples, and proof closure are reproduced in each mode.
A fresh workspace is mandatory; an existing result is never overwritten.

## Trust boundary and storage

Lean's kernel and the pinned ordinary library artifacts are trusted. The source
execution theorem uses the explicitly defined scalar-C fragment, rather than a
formalization of every feature in the C standard. Applying that model to the
compiled binary trusts the ordinary C compiler, runtime, OS, the documented
uint64/unsigned-long-long and ctypes ABI, successful printf formatting, and
hardware. No compiler-correctness theorem is claimed, and no application return
value is assumed as a platform fact. No native execution axiom occurs in the
selected mathematical proof chain.

Invalid-input rejection is exercised in the actual compiled program; the
exported `SourceLogWord` mathematical contract is specifically 2 ≤ n ≤ 10⁷.
No unverified C output is promoted into a logarithm premise. The generated
example statements become accepted only after their full Lean proofs compile.

All data are deterministic and small. Preserve source, dependency pins, accepted
proof artifacts, hashes and receipts. Redundant test copies, Python bytecode,
and temporary directories may be removed only after verified regeneration;
never remove the frozen original C program or another campaign's workspace.
