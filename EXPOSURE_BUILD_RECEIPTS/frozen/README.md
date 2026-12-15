# Reproduce the starting inputs

Use the full exposure_test history on a Linux x86-64 host. Work in a disposable checkout with no local edits. Use Python 3.11 and PyMuPDF 1.27.2.3 for the catalogue. Obtain the pinned Lean 4.34.0-rc2 and generic libraries as in the [parent instructions](../README.md). The reference compiler commit is 6a10ac8c22beadecabdbb0919c2b50214762f91d. The mathlib commit is 71a80585ee495fc24472fd0eaffc89d94e4fd8d6. The archived OpenAIQRH source library records its own toolchain, commit 7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a and mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. No separate full build of that upstream library is implied.

## Input identity

From the checkout root run the following in Bash. Use a fresh scratch location. The reconstruction reads existing files and selected archive members as data, validates each digest and atomically publishes the result. Every output file has mode 0444. Never use a repository checkout as a research mount.

```sh
set -eu
N="$PWD"
S="$N/EXPOSURE_BUILD_RECEIPTS"
F="$S/frozen"
W="$(mktemp -d)"
python3 -I -B -OO "$F/reconstruct.py" "$N" "$F" "$W/science"
python3 -I -B -OO "$F/replay_bank.py" "$W/science" "$F" "$W/bank"
python3 -I -B "$F/coverage.py" "$W/science" "$W/imports.json"
python3 -I -B "$S/corpus.py" "$F/papers.json" "$W/papers"
```

The reference result is **32,618 files** with SHA-256 `eb4020ae542b84b3b09d69a4be10f1b20e9c3e31226ea02a74f54d4c3d0f7d72`. The digest includes sorted relative paths, file modes, lengths and content hashes. The common directory digest using the same algorithm but preserving the actual file mode is `82917dcb2fcbe8fe2b19aa27c621efd2f8cea60b7836740ffd775e6abed33c76`. The paper catalogue digest is `076659de6a74e9ca281b798b7e0bcff69351cf333173b434afba43dc9e6e10c1`. Local PDF directories can follow the corpus command. The test used local original copies. If a publisher changes or removes bytes, recover the exact cited version. Never relax a digest.

### How to read the records

* `export.json` locks the reconstruction files and source archives. `visible.jsonl.gz` alone lists the final exposed files. `providers.jsonl.gz` assigns each distinct hash to an ordinary path, an archive member or a supplementary source. The supplement stores the independent and edited bytes, including pinned QRH source and its licences. A content provider may be a byte-identical copy at a different name.
* `projection.jsonl.gz` records the initial include, separation or withholding decision. Follow `decisions.jsonl.gz`, `removed.jsonl.gz`, `links.jsonl.gz` and `revision.jsonl.gz` in order. The final manifest takes precedence over every intermediate choice. None of those coordinator files are research inputs.
* `bank.jsonl.gz` maps 10,503 byte-identical fixed modules and three modules with neutral comments to their real files. The 14,881-entry bank also lists 4,373 regenerable modules and two further explicit exceptions. The Applications source excludes the later Ramanujan result, and the TextWorldRuntime heading has neutral wording. The original bank's object hashes cannot be applied to these two variants. The checker input audit covers all generator imports and resolves 660 ordinary files for 584 checker roots. It is a source and import check. Generated data and compiled proofs have separate statuses.
* `coverage.py` is a lexical import diagnostic. Files in different packages can have the same module name. It finds 3,840 generated grid imports, 105 other input and word imports, 68 generated FFT imports for the two production families and the diagnostic case and a separate LeanCert dependency without a tree-local provider. Use individual package locks. The projection does not compile as one Lake project.
* `primary91.json.gz` contains the original coordinator-only LCM type, assumption and source audit, reproduced by the primary stage of the parent recipe. The 91 results reuse the three freshly built provider sets. None are a discovery in this experiment.

## Build checks

For offline checks, define LEAN_PATH using only the pinned generic libraries. Place the matching lean executable on PATH. The exported guide describes the offline tools.

```sh
P="$W/science"
python3 -I "$P/tools/navigate.py" lcmUpto_not
python3 -I "$F/prove.py" --root "$P" --out "$W/originalNodes" IEANTN.Nodes.Lcm.v{1,2}.Conclusions IEANTN.Nodes.DudekPlatt.v{1,2,3,4}.Conclusions
python3 -I "$F/prove.py" --root "$P/Solutions/Reusable" --out "$W/syntax" LCMSourcePV.ASTRecursorCheck LCMSourcePV.ASTDeterminism CounterRendererSound
python3 -I "$F/prove.py" --root "$P/Solutions/Reusable" --out "$W/interval" ScalarArithmetic.AnalyticTransition ScalarArithmetic.FiniteLogUpperExecute CLogMathLower CLogSource CLogNativeRows
python3 -I "$F/prove.py" --root "$P/Solutions/Reusable" --root "$P" --root "$P/Solutions/CH2.v6" --out "$W/gm" SpectralGMRefined
LEAN_PATH="$W/gm:$LEAN_PATH" lean "$F/ActualAnalytic.lean"
```

For the two final revised caller packages use the parent originals and mixed recipes in a fresh scratch directory named scope4, replacing originals in their output paths. Then run `python3 -I "$F/labels.py" "$P" "$F/revision.jsonl.gz" "$W/scope4"`. This checks the original hashes and TOML structure, copies the final comment-only files and QRHGlobalIntervals, and builds both final packages.

## Exact numerical regeneration

Use the isolated Linux computation environment, mounting the reconstructed science tree at /network, generic Lean distribution at /generic/lean and a fresh writable directory at /work. The build uses clang from that distribution, the matching Lean headers and runtime, GNU time and the system C++ 11 headers. Stage word_run.py and layout56.json in /work first. These are coordinator reproduction commands. Do not add them to a live research mount.

```sh
set -eu
D=/network/Supporting/ScopedGridInputs
python3 -B "$D/generate_data.py" --environment "$D/environment.json" --out /work/words --jobs 4
python3 -B "$D/generate_chunks.py" --transcripts /work/words --out /work/checks
python3 -I -B /work/word_run.py run /work/layout56.json
```

Outside that environment use `python3 -I "$F/check_grid.py" "$N" "$WORKDIR"` with WORKDIR set to the scratch path used for /work. This independently checks all ten traces, the coverage of 122,880 cells and every one of the 3,840 source hashes against the original archived lock. It does not verify a numerical inequality. The C++ run also gave 56 rows and regenerated 533 additional Lean source files. Run `python3 -I -B -OO "$F/check_words.py" "$W/science" "$WORKDIR"` and compare the regenerated run56.csv byte for byte with output56.csv. This checks all 4,373 regenerated file and import identities. To check a representative grid transcript with the reconstructed Lean dependencies use the following.

```sh
python3 -B -I "$F/prove.py" --out "$W/checkers" --root "$W/bank" --root "$WORKDIR/checks/source" ScopedNumerical.Checkers ScopedNumerical.GridMemo ScopedNumerical.PrimitiveChunks ScopedNumerical.PointPrimitive ScopedNumerical.WordInterval ScopedNumerical.SumChunks ScopedNumerical.PrintMagnitudeTranscript ScopedNumerical.GridChunks.Fact0Row1.Chunk0000
LEAN_PATH="$W/checkers:$LEAN_PATH" lean "$F/GridAudit.lean"
```

The representative build compiled 69 modules. The separate consumer ExposureReplay.first_segment bounds the actual sum of the decoded expression on indices 0 through 31 of Fact0Row1 by 1,415,799,442,736,700 divided by 2¹⁰⁰. It converts the checked Boolean into a real inequality via checkUpper_correct and verify_upper. The [axiom output](grid-axioms.txt) contains only propext, Classical.choice and Quot.sound. This is a kernel proof of one segment. No new C++ correctness conclusion follows from that computation.

## Experimental boundary

The policy file locks the controller code hashes, premise sheet, assignment bundle, paper catalogue, model setting and pairing order before research. The eight admission records include reviewer decisions, scope limits and routing controls. They do not contain model credentials, user messages, private prompts, session histories or handwritten replacement answers. Publications include scientific claims and validated receipts separately. The private controller is required for live service access. Offline reconstruction alone cannot reproduce a stochastic model conversation. The order seed has no effect on model sampling. Neither a sampling seed nor a backend revision was supplied.

Each pair receives the same wall limit per individual computation and disjoint four-core affinities, alternating assignments according to the recorded queue. Both get the same common papers, private access to genuine publications and generic offline computation. Only the network arm gets the sealed science input. Additional estimates require explicit assumptions. The primary comparison grants no extra numerical premise. Source-first program verification requires correspondence to real source, formal execution, correctness and use in the mathematical consumer. Compiled execution remains subject to the stated toolchain, runtime, OS and hardware contracts. Native computation, a certificate comparison or a successful build alone establishes less.

## Fourier data and consumer imports

Use the same read-only offline environment and separate fresh working directories. The 24-stage producer consumes the original 2,520 coefficients and works on 16,777,216 points. The two 17-stage calculations are a population estimate and the older prime interval polynomial. The 13-stage control uses different grouping from production. The wrong grouping was rejected during rehearsal. The 24-stage compact version shares immutable data files with the original and adds two symbolic helper modules.

In the first directory run the following.

```sh
set -eu
Q=/network/Solutions/RH080Next.v1
python3 -I -B "$Q/dual/produce_fft_dag_certificate.py" --stages 24 --chunk-log 13 --pairs-per-module 524288 --out /work/plan24
python3 -B -OO "$Q/compact-proof-repair-v1/tools/derive_compact_candidate.py" --candidate /work/plan24 --out /work/compact24 --project-root "$Q"
```

In the second directory run the following.

```sh
set -eu
Q=/network/Solutions/RH080Next.v1
P=/network/Solutions/RHFrontier.v1/pv
python3 -B "$P/final/v2/generate_numerical_sources.py" --repository /network --out /work/inputs --preflight-only
python3 -B "$P/generate_population_v3.py" --out /work/population-input
python3 -B "$P/produce_population_fft.py" --stages 17 --witness /work/population-input/witness.json --out /work/population17
python3 -B "$Q/dual/produce_fft_forest_certificate.py" --stages 17 --out /work/old-fap17
python3 -B -OO "$Q/dual/produce_fft_dag_certificate.py" --stages 13 --chunk-log 9 --pairs-per-module 4096 --out /work/toy13
python3 -B -OO "$Q/compact-proof-repair-v1/tools/derive_compact_candidate.py" --candidate /work/toy13 --out /work/original13compact --project-root "$Q"
```

On the host, use FIRST and SECOND for the two working directories. Run `python3 -I -B -OO "$F/check_fourier.py" "$W/science" "$FIRST/plan24" "$FIRST/compact24" "$SECOND"`. The exact W4 inventory checks 1,020 original module source hashes and 937 data hashes. The final manifest covers 1,022 compact plus 74 other generated modules, 1,347 ordinary sources and 1,005 data files. The test verifies header imports through the W4 and population consumers. It does not compile the 2,443-module closure. Claims about inherited kernel proofs and source-level program correctness remain separate.

The offline manifest has a distinct hash. It remaps relocated files, binds 20 existing general-source edits and materializes all 11 D30 files from the unchanged 120 execution leaves. The two historical plan descriptors omit producer timing and replace a private absolute input location with a repository-relative path. These changes leave all generated mathematics and CSV hashes fixed. The scientific branch retains the old manifests. The full historical launchers may require capabilities unavailable inside the offline research environment. The commands above cover the numerical reproduction directly.
