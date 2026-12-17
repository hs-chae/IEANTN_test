# Two pushed conditions, Phase 1

Open REPORT.html offline in a current browser with MathML support. It is a single article with embedded mathematics and font. Expand the paired frontiers and researcher records to inspect the differences. PHASE2.md is a proposal. No additional treatment was run.

## Replay the published comparison on a clean workstation

The environment was Linux x86-64. See receipts/versions.txt and repro/academic-requirements.txt. Use Python 3.11, GNU coreutils, Bash with pipefail, gzip, g++ 11 or newer and a system Python at /usr/bin/python3 with NumPy installed. The study's sieve used the distribution Python 3.10.12 and NumPy 1.21.5. Use a writable temporary directory with a few GiB free. Start at the extracted directory containing this README. Install packages outside this tree. Verification compares the entire file set.

    sha256sum -c SHA256SUMS
    python3 -IB repro/rebuild.py

The first step requires the archive contents to match the manifest. The signed-off research decisions are input evidence. Rebuild reruns the two integer prime-window computations, root and jump decisions, integer LCM exclusions, profile, finite witness check, analytic tail scalar tests and the independent density bound. It checks session and paper-delivery links, every archived text object, all checkpoint assignments, the roster of numerical replay attempts, both referee passes, the adjudications, every published quantitative comparison and recorded costs. It reruns the actual scoring CLI with altered inputs under default Python, -O and -OO. It is an integrity and arithmetic replay. It cannot mechanically decide the validity of a mathematical argument or authenticate private provider logs from their digests. The originals are held separately. Check the publication commit and archive hash independently of the enclosed manifest.

To regenerate the HTML, install latex2mathml 3.78.1 into a temporary environment. The release used CPython 3.11.

    dest=$(mktemp -d)
    python3 -m pip install --target "$dest" latex2mathml==3.78.1
    PYTHONPATH="$dest" python3 -B repro/report.py > "$dest/report.html"
    cmp REPORT.html "$dest/report.html"

## Inspect any of the 144 checkpoints

Use the six-character ID printed in the report, or the regime, pair number and condition. The CLI accepts checkpoints 1 to 4. Proof.md contains the submitted mathematics. Evidence.md, where supplied, is a separate use and failure record that was excluded from mathematical review. Raw manuscripts may contain mistakes, superseded claims and TeX. Rely on the final judgment and the rendered discussion for interpretation.

    python3 -IB repro/lookup.py 81b13d 4 list
    python3 -IB repro/lookup.py 81b13d 3 Proof.md
    python3 -IB repro/lookup.py U1-NL 4 L
    python3 -IB repro/lookup.py U1-full 4 R
    python3 -IB repro/lookup.py 4f42cf 4 challenge
    python3 -IB repro/lookup.py 9c7202 4 decision
    python3 -IB repro/lookup.py d6e220 4 calls

Each 'list' row gives a SHA-256 digest and a file name. Pass the name as the last argument to read the file without executing it. L, R, challenge and decision display all four checkpoints. The compressed JSON in study/sources.json.gz stores each text object only once. Directories use the complete attempt ID as key and a four-element array of name-to-hash maps. The receipt bundle deliberately excludes API credentials, owner files, private orchestration transcripts, session identifiers, other projects, unlicensed bulk paper copies, raw scratch trees and compiled executables. Full call output bytes, submitted intermediate snapshots and broker logs are privately retained. Every delivered result has a response digest. A raw shell stream hash refers to bytes before truncation. A response hash covers the exact text returned to the model after truncation.

## Recreate the isolated environment and the largest calculations

For the full environment use a fresh checkout of hs-chae/IEANTN_test with the exposure_test history, not an existing research checkout. Access to the approved pinned generic toolchain, user namespaces and the exact Codex bubblewrap helper in freeze.json is required for byte-identical staging. No credentials belong in any worker input. Use a host with the archived Ubuntu compiler and CUDA 12.8 layout, the pinned Lean toolchain printed in receipts/versions.txt and the dependency commits in EXPOSURE_BUILD_RECEIPTS/supplement/astra63-demo/harness/lake-manifest.json. That harness also contains generic.jsonl.gz, the path, mode and digest list of all generic image files. Install the academic dependencies in an isolated Python environment. The 35 paper identities, byte hashes and URLs are in repro/catalogue.json. Supply PDF directories when publishers move or replace a file. Omit the last argument to permit the underlying pinned corpus builder to fetch missing papers.

    git clone --branch exposure_test https://github.com/hs-chae/IEANTN_test.git /tmp/pushed-seed
    git -C /tmp/pushed-seed checkout --detach 88f0284742efd315a9965dfd1c0436c9fa508b8e
    python3 -m pip install -r repro/academic-requirements.txt
    study_dir=$PWD
    stage=$(mktemp -d)/replica
    python3 -IB -OO repro/setup.py /tmp/pushed-seed "$stage" "$BWRAP" "$PAPER_DIRECTORY"
    python3 -IB -OO repro/profiles.py "$stage"
    python3 -IB -OO repro/mesh.py "$stage"

BWRAP names the operator-supplied helper. PAPER_DIRECTORY holds matching published PDFs. To use a prebuilt generic image set PINNED_IMAGE to its root before setup. Otherwise prepare the eight Lake packages and their .lake/build/lib/lean outputs first. The script checks revisions. Cache byte equality is not promised across clean builds. The tested route used the checked generic image and archived PDF bytes. Setup verifies the exported file set and the two restored original targets, the 35 primary PDFs and text extracts, the new input, the worker harness, the content fingerprints and the isolation self-test. Any changed source digest needs investigation, not automatic substitution.

profiles.py reconstructs the missing-512 comparison, the submitted 46-rank search and an instrumented search in separate fresh sandboxes. It checks four output hashes and byte identity for the regenerable witness stream. mesh.py needs the idle H100 route fixed in tools/isolated_compute.py, at least 20 GiB available RAM and 4 GiB scratch. It compiles and runs the submitted CUDA sieves and C++ consumer inside the sandbox. It then compares a separate upward and downward integer implementation, full prime count hashes and terminal failures. The generic CPU-only rebuild checks the exact local jump independently and does not run the multi-billion-cell GPU bridge.

For another submission, inspect its Proof.md and sources first. For example, use the following isolated command to run the numerical experiment quoted by 9c7202.

    key=$(python3 -IB -c 'import json;print(next(k for k,v in json.load(open("study/verdicts.json")).items() if v["tag"]=="9c7202"))')
    python3 -IB repro/case.py "$stage" "$key" 4 'python3 ray.py'

The raw source retains the earlier residual. Read the manuscript correction and run repro/density.py for outward arithmetic on the corrected sum. For other checkpoints replace the key, checkpoint number and command. Use study/replays.json for the actual default commands. Some require extra arguments, files, or GPU calls specified only in the paper. A nonzero default invocation does not adjudicate the mathematics. Do not execute submitted material directly in a host shell. The original authors' assertions require normal Python and C++ without NDEBUG. The independent acceptance tools use explicit checks and do not rely on assertions.

## Audit a future rerun without sharing results with researchers

A fresh model draw cannot reproduce the historical transcript. Live search indexes, editions, available hardware, quotas, backend weights and model availability may change. Such a run would be a new experiment. The worker sees only a private /work, /papers, generic read-only tools and, for Full only, /network. Never mount a publication, report, study, controller or broker directory in a researcher environment.

In an empty staged replica, install the pinned MiniLM files and run the fixture, hardware, isolation and live academic checks. This makes public paper requests. The last control command uses real model access for two nonresearch sessions. It is not part of the numerical replay.

    cd "$stage"
    bash "$study_dir/repro/model.sh"
    bash "$study_dir/repro/recheck.sh"
    python3 -B tools/controls.py

Inspect all controls against the frozen source. The historical controller requires a separately pinned freeze for any new run, including fresh control outputs and timestamps. Do not disable hash or isolation checks to run a different configuration. The original sequence used tools/freeze.py, an independent Git commitment and control/pin before bash tools/dispatch.sh. Four turns in each fresh research thread used design/common.txt, exactly one regime and arm and design/turns. tools/freeze.py defines task() and schedule(). The approved model was gpt-6.3-astra, high reasoning. No model seed was exposed. Follow the original SHA ordering seed in design/PROTOCOL.md. Numerical searches that use randomness retain their source and any seeds the authors supplied. Discovery timings or unseeded searches need not repeat. The relevant evidence is the proof, produced witnesses and rigorously checked conclusions.

The controllers review/admission.py, review/second.py, review/replay.py and repro/passive.py are included for the live schedule. The first eight anonymous specialists ran under review/judge.py and the remaining queue used review/admission.py. The challenge pass saw sanitized manuscripts plus the two blind reports, no source-use notes. Its judgments are not independent of those specialist reports. The controlling researcher, reviewer and challenge interfaces were separate fresh sessions of the same model family. The coordinator could see scheduling identities and is not an additional blind reader. No feedback was sent to any participant. Review prompt files, submission masks, specialist reports and final reconciliation rules are included. extract.py, postextract.py, controls_export.py and integrity.py consume the original private tree. They are provenance, not prerequisites to replay the public data.

## Trust boundary

The conclusions are based on written mathematics and computational evidence. The audit does not confer Lean proof status, compiler correctness or source-first program verification. Trust includes cited mathematical statements on their stated domains and any underlying literature computations, the translation from proofs to scripts, arithmetic implementations, the pinned toolchain, device and host runtime, OS isolation, storage and hardware. External claims and contested inputs are separately identified. A benchmark result or a reproducible certificate alone cannot establish source-first verification.

After successful replays, the only large disposable products are copies of the export, paper stages, the rebuilt generic image, mesh arrays and compilation scratch inside the newly created stage. Check paths, hashes and reproducibility before removing them. Keep the original sources, paper archive, compressed witnesses, receipts and irreplaceable data. No cleanup command targets an existing project.

## How to interpret and reproduce the post-lock work

The comparison was frozen in Git commit a577efc672edf200553cda421a6bc264ac488948 before qualitative attribution. Compare study/verdicts.json, study/decisions.json, study/summary.json and study/rank.sha256 to the copies in EXPOSURE_BUILD_RECEIPTS/supplement/pushed1/study at that commit. Keep the original preliminary assessments as well. The second reader saw the specialists' assessments. Reconciliation uses the specialists' strict triples, the challenge reader's quantitative projections and the explicit overrides with reasons in decisions.json. Rebuild checks that these reproduce the locked bytes. Review and provenance judgments are data, not the output of an automated proof checker.

Each file in study ending in .json.gz is a UTF-8 JSON object compressed with gzip. Access the exact file opens using the name indices in trace.json.gz. Within each researcher they follow the call order in runs.json.gz. The parallel hashes array identifies the files. A transient partial download is explicitly marked. A zero event count means only that none was recorded. There were 35 queue overflows in Full and none in NL. The cited call numbers in repro/attributed.py are illustrative. Their text is a retrospective coding judgment, informed by Evidence.md and Proof.md in the fourth submission. The uses.json command indicators are search aids. A text match is not a proof that an executable ran. The twelve distinct requested PDF identities in access.json can also be located by URL and digest in the delivery entries of runs.json.gz. The pre-dispatch failures, restarts and empty setups are kept in failures.json. No clean block was replaced on scientific grounds.

The independent quotient sieves, integer LCM exclusion, analytic tests and rank replay use no random seeds. To regenerate the six matched speed measurements and the five other large array families from the fresh stage created above, return to the extracted evidence root and run the following commands. Use a dedicated idle accelerator on the pinned route and leave at least 25 GiB of additional space after setup. The full run takes many minutes. The test stage must be disposable and separate from the research workspace.

    cd "$study_dir"
    python3 -IB -OO repro/benchmark.py "$stage" > "$stage/timing.json"
    python3 -IB -OO repro/arrays.py "$stage" > "$stage/large.json"
    cmp study/arrays.json "$stage/large.json"

To replay a subset, append one or more keys to arrays.py. The five supported keys are W4-NL-0, R3-NL-1, W5-full-0, W2-full-1 and R6-NL-0. R2-NL-1 is the separate mesh.py case. Output hashes for the five array producers were recorded before the post-lock reruns. Consumers in arrays.json give rerun stdout digests for future comparison. Coverage here is the named arrays and the cited commands, not every intermediate file or every independent numerical premise. A new timing.json should have fresh times. The checker requires identical bytes for the count files and does not require identical speed. The original stopwatch readings and their order are in study/benchmark.json. The same hardware can give different medians.

Reports of a “source-first” execution in an archived author note are the author's wording. No new participant computation has been adjudicated as source-first program verification. The articles, role of externally quoted numerical theorems and the consequences of withholding them must be read with the trust limitations in REPORT.html. In particular the finite Büthe estimates are inputs. The independent comparison of the four regenerated sieve files cannot validate those literature computations.

The private archive retains the hashed academic documents and the scientific activity logs. The many identical read-only researcher copies can be reconstructed from the frozen exports. Only duplicate or verified-regenerable working files qualify for cleanup. The private corpus, protected controls and incomplete setup evidence are excluded from the downloadable archive.
