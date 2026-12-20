# Offline integrated discovery · Phase 2

Open FINAL_REPORT.html directly, even offline. The page embeds the font and all of the mathematical comparisons. Links lead to supporting files on exposure_test. The corresponding relative paths are in this archive. The study unit is a matched pair. It has no relationship to a production Lean build.

## Recompute the evidence tables

Use a clean directory on x86-64 Linux, Python 3.11.14 with the standard library, Bash, coreutils and g++ 11.4 with libubsan and OpenMP. Unpack the ZIP, change into its top directory and leave the contents unchanged. The checks need no model, credentials, GPU, specialist Python packages or internet.

    python3 -IB -OO repro/manifest.py
    bash repro/check.sh
    OMP_NUM_THREADS=12 bash repro/check-windows.sh

The manifest must be trusted against the Git version or the independently delivered archive hash. check.sh validates all recorded decisions, recomputes exact comparisons, uncertainty, normalized endpoints, additional analytic enclosures, arithmetic counterchecks, the local Ramanujan bracket, source indexes, consumption records and sealed evidence. It does not execute arbitrary researcher code. check-windows.sh performs the independent finite prime sweep through band 37 and a second algorithm on the three critical bands. It is CPU-intensive. Neither command proves the reliability of the machine or adjudicates a written proof automatically. To regenerate the report, install latex2mathml 3.81.0 into a separate environment and run the following commands from the extracted directory.

    python3 -B repro/render.py > ../regenerated.html
    cmp FINAL_REPORT.html ../regenerated.html

## Inspect a proof or computation

Use the stable eight-digit identity printed in the report or its unique prefix, followed by checkpoint 1 to 4 and a file name. Use list for a directory. Each item is retrieved from a content-addressed text archive rather than executed. To avoid changing the inventory, write extra files outside the archive.

    python3 -IB repro/lookup.py a02 4 list
    python3 -IB repro/lookup.py a02 4 Proof.md > ../proof.md
    python3 -IB repro/lookup.py a02 4 final.py
    python3 -IB repro/lookup.py a02 4 masked/Proof.md
    python3 -IB repro/lookup.py 629 4 X
    python3 -IB repro/lookup.py 0e9 2 replay
    python3 -IB repro/lookup.py 119 4 trace
    python3 -IB repro/lookup.py e46 4 paths

The additional selectors A, N, D, X return analytic, numerical, downstream and adversarial opinions respectively. Decision, trace, calls and paths use lowercase selectors. The primary masked manuscript and the original sealed text can differ in path and identifier masking. See study/masked.json.gz under edits. The text submissions are evidence. Some of the original scripts intentionally depend on Python assertions, so the replay environment keeps them enabled. The package's acceptance checks use explicit errors even under Python optimization.

## Run the archived numerical programs without private sources

The scientific scripts can also run without the papers, author capsules, model or Lean cache. This independent convenience route retains the same namespace launcher. It mounts empty read-only directories in place of the common papers and generic image, with no Full library. It cannot reproduce the discovery environment. Use the matching Ubuntu toolchain with Python scientific libraries, GCC, GNU coreutils, /etc/nvcc.profile and the two hash-pinned launcher binaries described below. Save the sandbox outside this archive.

    cpu=$(mktemp -d)
    python3 -IB repro/portable.py "$cpu/view" init "$BWRAP" "$RG"
    python3 -IB repro/portable.py "$cpu/view" cpu a02 4
    python3 -IB repro/portable.py "$cpu/view" cpu 629 4
    python3 -IB repro/portable.py "$cpu/view" cpu 119 4

The extra modes gpu, windows and long accept only the specific assignments supported by the accelerator, wider and long scripts. The last two arguments are always the identity or unique prefix and checkpoint. For the 75-second combined GPU timeout use the split wrapper on the staged view. This numerical-only mode cannot stand in for a historical session. The archived code and every submitted proof remain inside the bundle.

## Restore the research environment

There are two reproduction levels. The independent results and analysis above use only this package and a normal toolchain. Reconstructing the exact research mounts and rerunning submissions requires the pinned external inputs. The offline participants never saw the provisioning commands. Pre-stage the editions first on a separate machine. The recovery scripts reject changed bytes. An unavailable article or a publisher replacing its PDF requires the recorded edition from an authorized archive. The common extraction also needs the pinned npm package and the two frozen semantic index model files.

    work=$(mktemp -d)
    git clone --branch exposure_test https://github.com/hs-chae/IEANTN_test.git "$work/seed"
    git -C "$work/seed" checkout --detach 4520282a38469b735a585512d3fbd3c92f4b2bde
    git clone https://github.com/teorth/IEANTN.git "$work/upstream"
    git -C "$work/upstream" checkout --detach c5279c561371cb0aa5775c2025407b7fd5c7252c
    python3 -m pip install -r repro/academic-requirements.txt
    npm install --prefix "$work/viz" @viz-js/viz@3.17.0
    export VIS_PACKAGE="$work/viz/node_modules/@viz-js/viz"
    python3 -IB repro/get_articles.py "$work/pdf"
    cp -r repro "$work/repro"
    cp freeze.json "$work/"
    (cd "$work" && bash repro/model.sh)
    export MODEL_DIR="$work/control/model"

Set GOLDBACH to the authorized Goldbach source root and LCM_CAPSULES to the authorized LCM source collection referenced by tools/extend.py. The historical consumer overlays and held-out experiments are excluded. These source collections, restricted article bytes, platform binaries, proprietary model sessions and private host state are not republished. Supply BWRAP and RG as absolute paths whose basenames and digests match tools/bwrap and tools/rg in freeze.json. For byte parity set PINNED_IMAGE to the frozen generic toolchain tree. Otherwise prepare Lean 4.34.0-rc2 and the built dependency packages at the revisions in receipts/inputs.json in the seed checkout. That fallback checks source pins and cannot promise identical local build caches.

    unshare -Urn -- python3 -IB -OO repro/materialize.py "$work/seed" "$work/upstream" "$work/staged" "$work/pdf"
    python3 -IB -OO repro/offline.py "$work/seed" "$work/staged" "$BWRAP" "$RG"

The matched staging replay in preflight/stage2.log used local immutable article copies and the pinned image. Its clean view rebuilt the 378 upstream sources. A usable Linux namespace and bubblewrap setup is required. The controller, host filesystem, credentials and evaluation data must stay outside the participant mounts. Do not run generated source directly on the host. The following optional commands write scratch directories in the fresh staging root. Use a fresh destination for every new run.

    stage="$work/staged"
    taskset -c 0-2 python3 -IB repro/replay.py "$stage" a021eedb
    taskset -c 0-2 python3 -IB repro/adverse.py "$stage"
    python3 -IB repro/accelerated.py "$stage" 0e908081 4 "$work/accelerator.json"
    python3 -IB repro/wider.py "$stage" "$work/wider"
    python3 -IB repro/split.py "$stage" "$work/split" f96
    for key in 6ca7cb7e 9670a550 fb1a6abe; do
      taskset -c 0-17 python3 -IB repro/long.py "$stage" "$key" "$work/$key.json"
    done
    (cd "$stage" && python3 -B tools/smoke.py nu transport cover witness23 cuda leanNu leanT leanCover scoped)

Choose CPU IDs within the available affinity. Omit the alias from replay.py to try all 144 CPU routes. Each runs in a fresh view. Failures and timeouts are part of the result. The extended runs parallelize independent submitted blocks for 6ca and 967, and keep the complete script for fb1. Additional accelerator routes are bb244da6 and 6733ae64 at checkpoint 4 and 0e908081 at checkpoints 2, 3 and 4. The earlier 0e9 build is retained for diagnosis of an out-of-range access. Use isolated disposable hardware for untrusted GPU code. The device launcher expects the recorded H100 NVL at PCI 01:00.0, CUDA 12.8 and compatible host libraries. It serializes GPU jobs. Inspect study/gpu, study/wider and study/long for exact commands, statuses, timings and hashes. Re-running over the original evidence is unnecessary and prohibited by the replay scripts. Timings, physical scheduling, linked binaries and some floating outputs can vary.

## Evidence map

* design/PROTOCOL.md, common.txt, NL, full, turns, CHALLENGES and freeze.json give the allocations, exact task and round texts, seeded pair order and identities. design/PV_ASSET_LEDGER.md and preflight distinguish original assets from discoveries.
* receipts/INPUTS_MANIFEST.json, common.jsonl.gz, network.jsonl.gz, versions.txt and the smoke receipts identify input bytes, editions, toolchains and scope. The archive does not contain an unrestricted copy of the Full treatment.
* study/runs.json.gz stores accepted trial and reader receipts. Study sources, masked files, reviews and recheck are JSON in gzip. sources.json.gz indexes all eight research seals per trial and carries recoverable text objects. failures.json records attrition. Large scratch files are represented by hashes and regeneration instructions where possible. Only scientific evidence and de-identified receipts are exported. No hidden reasoning or private session transcripts are needed.
* study/mathlock.json commits the masked evidence and scores. study/mapping.json opens the assignment. adjudication.json, projections.json, scores.json, alternative.json, contrast.json and sensitivity.json distinguish decisions, submissions, exact ordering and sensitivity. math contains the independent mathematical reductions.
* study/trace.json.gz, uses.json, pathways.json and cost.json distinguish observed access, researcher claims, assessed reuse and resource samples. The treatment contrast is access plus encouragement. No replay is a fresh causal arm.
* Prose reports summarize the audit. The exact masked proofs and checks take precedence over rounding for display. A fresh draw of a hosted researcher cannot be regenerated deterministically. Provider sampling seeds and model weights were unavailable. No autonomous sessions are started by these reproduction commands.

## Supplemental independent checks and unredacted replays

The standalone directory created above can check the unchanged primes.h with the full reference comparison. To rerun the original four submissions with license and attribution comments intact use the original mode. Use fresh output directories if repeating. The header mode verifies every returned entry for five cutoffs. The original mode checks each exit and the complete stdout digest against the masked run. CPU mode reports rather than enforces byte equality because some submissions print timings.

    python3 -IB repro/portable.py "$cpu/view" header 42f 4
    for key in 42f c15 b9e e59; do
      python3 -IB repro/portable.py "$cpu/view" original "$key" 4
    done
    python3 -IB repro/abundance.py
    python3 -IB repro/cubes.py
    python3 -IB repro/mutate.py

For the staged view use the following two commands.

    python3 -IB repro/header.py "$stage"
    taskset -c 0-11 python3 -IB repro/originals.py "$stage"

To repeat a separated accelerator launch on a compatible isolated H100, the standalone form is python3 -IB repro/portable.py "$cpu/view" split f96 4. The portable launcher is a numerical convenience, never a replacement for the private research inputs. See repro/accelerated.py, wider.py, split.py, long.py and study/supplement.json for precise recipes, time limits, observed differences and per-stage output hashes. Preserve each attempt before starting a new one. Use only a disposable isolated working location for submissions and do not execute their shell commands directly in the archive.

Use study/pathways.json for final proof paths, hashes and inspected network files. A lookup for paths returns a pair of turns. A lookup for calls includes the full admitted and rejected command metadata. The private service transcripts and hidden reasoning are excluded. The two submitted copies of primes.h and the modified code carry the participants' license notices in their unmasked directories. Use those originals when extracting code for further work.

The accompanying validator negative suite makes its own disposable copy. It runs each designated CLI normally and under both Python optimization flags. A mathematical adjudication remains a human-readable research judgment even when this consistency suite passes.
