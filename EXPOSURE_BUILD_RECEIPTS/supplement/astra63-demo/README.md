# Reusing mathematical structure under new inputs

Open REPORT.html offline. It contains the mathematical argument, comparisons, exceptions and trust statement. The design, raw authored manuscripts, Lean files and programs are research records. The two protocol locks are 6c558589a2839ac01942617b0d75509694a77e2f and 6a9cb8d3a6a839af7c71484420506ee957713c63 on hs-chae/IEANTN_test, exposure_test. The earlier experiments end at b1d307ed1f021624a13c61225c46f60252bc5ea2 for purposes of this freeze. No earlier outcomes are reclassified.

## 1. Recompute decisions locally

Run from this folder in a clean extraction. No account, web access or Lean is needed. Python 3.11.14 was used. Compare the archive and manifest with the pinned publication for authenticity. A checksum stored beside its file only tests consistency.

    python3 -IB repro/manifest.py
    python3 -IB repro/analyze.py
    python3 -IB repro/checks.py
    python3 -IB -OO repro/verify.py
    python3 -IB repro/mutate.py

The commands check the release inventory, locked task assignments, full matched population, partial blocks, seat identities, reviewer coverage, file hashes, paired statistics, numerical inputs and independent examples. The mutation suite invokes the score CLI with normal, -O and -OO execution. It tests rejection of incomplete or duplicated inputs, bad statuses, false access, wrong hashes and broken proof links. The checks rederive the recorded results from the sealed, reduced evidence. A new mathematical review and a compiler replay are separate operations.

Run design/derive.py and repro/{cases,triples,endpoint}.py directly to print the four grants, nine-prime exchange, exact three-prime samples and polynomial endpoint calculations. These programs use integer and rational arithmetic. No stochastic sampling or floating-point decisions are involved in these independent checks. The original researchers' programs are preserved as authored, including ordinary assertions, failed examples and approximations. Never treat their exit codes as a proof of the whole domain.

## 2. Rebuild the data views

Use Linux with user, PID and network namespaces already supported, Python 3.11 with PyMuPDF 1.27.2.3 for the controller, and the pinned repository from GitHub. The historical worker image used /usr/bin/python3 3.10.12. The paths below are example absolute paths that the operator chooses. Use a new scratch directory. Keep it outside both checkouts.

    git clone --branch exposure_test https://github.com/hs-chae/IEANTN_test.git /scratch/ieantn
    git -C /scratch/ieantn checkout --detach b1d307ed1f021624a13c61225c46f60252bc5ea2
    python3 -IB repro/materialize.py /scratch/ieantn /scratch/views /path/to/original-pdfs

The last argument is optional. Without a byte-matched local PDF collection the historical corpus builder tries the original URLs. A publisher may move an article. Use the exact filenames and PDF digests in EXPOSURE_BUILD_RECEIPTS/supplement/astra63-rh/catalogue.json. The run checked all 35 PDFs and extracted transcripts against that edition, including the original order. We do not redistribute third-party PDFs. The six view fingerprints include file modes. The two restored supporting sources have mode 0664 on disk, while the read-only sandbox mount applies to every view. Start with umask 002 if creating these views on a separate host. The original export builder also applies mathlib API edits. For example, LcmDev.v2 uses prod_le_prod₀ at three sites. Its exact rendered digest is checked by proofs/vary.py.

## 3. Compile and run the actual evidence

A separate private staging root is needed for untrusted code. Do not run researchers' scripts directly on your host. Install Lean 4.34.0-rc2 (commit 6a10ac8c22beadecabdbb0919c2b50214762f91d) and the Mathlib cache for revision 71a80585ee495fc24472fd0eaffc89d94e4fd8d6. The full Lake pins are in harness/lake-manifest.json. The following setup copies only generic toolchain files into the offline mount. Binary paths are examples. Use the static bwrap binary supplied with the matching Codex installation, SHA-256 512b7d47b27de10e13e86525a03d43c1a85422021b013bb15dc6384ae51f6425. Verify the hash first. The sandbox must pass all its checks. Do not change host protections to run it.

    (cd /scratch/ieantn && lake exe cache get)
    python3 -IB repro/setup.py /scratch/ieantn /path/to/bwrap /scratch/replay /path/to/original-pdfs
    python3 -IB repro/rebuild.py /scratch/replay coordinator
    python3 -IB repro/rebuild.py /scratch/replay L1-U-a-full-1 L2-R-a-full-0 P2-R-b-prose-0
    python3 -IB repro/rebuild.py /scratch/replay all
    python3 -IB repro/consumers.py /scratch/replay /scratch/fresh-consumer-receipt.json
    python3 -IB repair/replay.py /scratch/replay

To replay selected common consumers append their exact IDs to consumers.py after the fresh receipt path. The separate correction in repair/ imports the unchanged P1-R-b-prose-0 proof. Generation uses SymPy 1.14.0. Its algebra and eventual sign are checked by Lean. The analytical expansion remains a hypothesis. The coordinator route uses proofs/check.sh in the sandbox and prints four separate axiom lists. It generates StableBounds.lean and VariableWitness.lean deterministically. Neither coordinator proof changes the experimental scores.

Historical identity replication used PINNED_IMAGE pointing at an independently staged generic compiler and library image, checked against the 133,380 entries of harness/generic.jsonl.gz. The same optional environment variable in setup.py selects this mode. A fresh build from the pinned repositories may differ in modes, traces, object or cache bytes. It can still replay the mathematical proofs. Strict experimental launch requires the original complete image hash. We exercised staging from an authenticated local PDF cache and the original pinned generic image, including a fresh reconstruction of every mathematical view. An unaided Internet-only dependency bootstrap was not tested.

The all option reruns the archived top-level numerical Python files and Lean builds in new private work directories. It verifies exit statuses and reported axiom lists for the main study, compares ordinary output hashes, and checks the exact requested type and named dependency traversal for the Lean experiment. A reproduced historical failure is reported as such. Review differences in generated outputs before drawing conclusions. Timing, compiler diagnostics, process overhead and binary digests can depend on the host. The worker-facing Lean and Python paths contain no history or experimental scores.

## 4. Evidence map

- design/ contains the two input generators, tasks, evaluation prompt, content projection, prose digest and matched order. The schedule seed is Exposure-mechanisms/20261216/crossover1. The follow-up uses StabilityTransfer/20261216/ followed by the seat key. The service exposed no sampling seed.
- port/ contains the separately frozen exact theorem, task, matching, runner and independent expected-type and dependency audit. Its d and e sessions are exploratory. The a and b sessions are primary, c is the preplanned ablation. U and R denote unconditional and RH-permitted assignments. The last digit is the whole-block attempt number.
- study/trials.json.gz contains submitted-file hashes, event summaries, token records, blinded judgments, interruption labels, timings and compiler receipts. First and second are independent readings by the same model family. study/results.json contains matched rows, excluded submissions, discordant comparisons and leave-one-block ranges. The formal versus prose difference bundles multiple changes.
- study/artifacts/ contains original scientific deliverables, including failed attempts. A participant's use of words such as verified does not confer a verification status. study/audits/ contains logs for the transfer exercise. study/timeline.json records calls, changed files, relevant line matches and exit diagnostics. A line match requires a recorded file access and the same trimmed line of at least 24 characters in the displayed reply. Common lines can match several locations. Inspect the attributed source and manuscript together. study/paper-log.json distinguishes delivery, search and pending requests, with response fingerprints. Private prompts, full trajectories and identities are excluded.
- consumers/ and study/consumer-builds.json cover post-study adapters for the perturbation problems. The adapters do not edit the participant code. Each proves the identical target at its assigned inputs after importing the actual IEANTN node. A helper theorem alone does not qualify. No accepted research result was inserted into the production graph.
- study/controls.json covers launcher controls, study/broker.txt the live discovery tests and study/rebuild.txt the regenerated inputs. Wall times are per session. Raw launcher fields deliberately have a launcher_ prefix. They exclude some descendant work. Use meter for independent in-sandbox CPU and peak RSS. The RSS figure is a maximum for a child, not a simultaneous sum. Private controller receipts remain the trust anchor for timing, association, redaction and model identity.
- Re-render the article with latex2mathml 3.78.1 and the included STIX Two Math font under its OFL. Use python3 -B repro/report.py /scratch/new-report.html. No scripts or external fonts are needed to read it. The article links the pinned original code and the published evidence. Raw author manuscripts use their original mathematical markup.

## 5. Reproduce the causal checks and the additional consumer

Run the following after the all, consumers and repair builds of section 3, before removing the isolated replay directory. The second and later commands need new output paths. They leave the experimental scores unchanged.

    python3 -IB repro/source.py /scratch/replay
    python3 -IB repro/intervene.py /scratch/replay /scratch/ablation.json
    python3 -IB repro/kernel.py /scratch/replay /scratch/modules.json
    python3 -IB evolution/replay.py /scratch/replay /scratch/four-implementations.json

The source check reconstructs the extraction in L3-R-d-formal-0. It also counts occurrences of the normalized product proof, reads and proof dependencies independently across the transfer sessions. The intervention holds Answer.lean fixed while modifying a scratch copy of the support file. The expected outcomes in order are success, success, a missing normalized-product field, success. The recorded negative diagnostic is intentional.

The kernel replay locates the correct staged builds by complete module source digests and checks their object digests. It invokes leanchecker with explicit module names for every accepted transfer, endpoint repair and prime-count adapter. It verifies the set of printed replay lines. Imported library objects remain trusted. The kernel is the same one used by Lean. Never invoke this leanchecker with a flag alone. This binary treats a missing target as a request to scan all visible modules.

The evolution replay changes one import in the Formal answer and uses three unedited comparison answers. Each is compiled independently with the identical downstream source. Propagate.lean reuses the old prime selection and consumes the new weighted theorem to obtain a positive relative gain on the original ray. Instance.lean takes the actual Dusart node proposition as a hypothesis. Trace.lean checks the active dependency paths. The new proof is an experimental alternative consumer, outside the registered graph. The local solution exports are based on the work of Terence Tao and other IEANTN contributors, as credited in the original files. LICENSE contains the Apache 2.0 terms for that code. Contributor notices and descriptions of the transformations are preserved.

## 6. Replication with fresh model sessions

This is optional and requires a separately authorized research allocation. Never mix a new experiment with the historical evidence. Use another clean setup.py root with the exact pinned generic image. The controller needs Python 3.11 with harness/academic-requirements.txt, Codex CLI 0.178.0, controller-side native sign-in, the named model, and the Linux CPU sets selected by the harness. Recheck affinity and available memory before dispatch. The relay uses unprivileged namespaces, a separate Python installation, /usr/bin/time and the pinned static bwrap. Do not weaken the hook, tool, image or mount checks to accommodate a different machine. Verify the separate 35-paper cache and the model fingerprints. The only portability edit to the locked tools changes the path to the prior export manifest in freeze.py.

Starting inside the new staging root, reproduce the preflight before any research. These steps contact the model and scholarly services. The publication clone here is local and separate. The commands do not publish a new study.

    git clone --branch exposure_test https://github.com/hs-chae/IEANTN_test.git publication
    git -C publication checkout --detach 6a9cb8d3a6a839af7c71484420506ee957713c63
    cp control/revision.json control/model/
    bash model.sh
    python3 -IB tools/runtime.py metadata catalog
    python3 -IB tools/runtime.py fixture probe
    python3 -B tools/controls.py
    python3 -B tools/pilot.py
    python3 -B tools/exercise.py
    python3 -B tools/freeze.py

Review the fresh metadata, fixture, academic retrieval results and all checks. Verify every frozen file against the historical lock allowing only the manifest path edit, then commit the new local lock.

    study=EXPOSURE_BUILD_RECEIPTS/supplement/astra63-demo
    cp public/freeze.json publication/$study/
    git -C publication add "$study/freeze.json"
    git -C publication commit -m 'Freeze independent replication before any research'
    git -C publication rev-parse HEAD > control/pin
    echo 6a9cb8d3a6a839af7c71484420506ee957713c63 > control/port
    mkdir -p public/study
    python3 -B tools/experiment.py

In parallel run public/port/runner.py and the five watchers judge.py, replay.py, numerical.py, measure.py and port_replay.py with python3 -B. The transfer runner waits for main completion. Keep the study root private. Preserve records of all setup failures. Wait for all watchers to finish, then run python3 -B collect.py, python3 -B traces.py and python3 -B finish.py. Use a distinct staged snapshot for independent clean builds. portable.py is the historical live driver, with a study-specific session-count guard. Use repro/rebuild.py on the fresh snapshot for a replication with a different exclusion count. Do not apply the historical case selections, verdicts, receipts or hard-coded article text to new sessions. Fresh controls and a new evaluation are necessary.


## 7. Read the evidence by seat

Use study/index.json to look up all 121 submissions. The zero-based trial index points to the corresponding member of sessions in study/trials.json.gz. Its events join to study/timeline.json by seat and call number. For paper requests the broker ledger includes the response fingerprint, delivery metadata or a list of bibliographic matches where available. A delivery may be a repeated request for a local paper. The index regenerates with python3 -IB repro/checks.py --emit. The standalone article includes direct file references. The research manuscripts represent the participants' own claims, including errors.

The single unscheduled memory intervention is documented in study/limit.json. The proof files of L3-R-e-flat-0 had been built at call 12 and their recorded hashes are unchanged at submission. A flag-only help command at call 13 caused a broad module scan. We signalled that command near 299 GiB of resident memory. The seat continued to submission. Its full 801.44-second call is retained. Do not try to reproduce resource exhaustion. Use the exact named-module replays for the scientific evidence.

For a fresh model replication, record resource safeguards before dispatch and apply them uniformly. Retain setup interruptions and rerun whole affected blocks. The planning documents and frozen source specify the original budgets. A clean replication may have different incident and retry counts. The historical offline verification includes those exact counts and fingerprints.
