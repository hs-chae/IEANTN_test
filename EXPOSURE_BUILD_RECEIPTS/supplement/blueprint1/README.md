# Common PNT+ blueprint, two pushed assignments

Open REPORT.html offline in a current browser. Its mathematics, font and figures are local. This packet records one Phase 1 comparison. The preregistration on hs-chae/IEANTN_test, branch exposure_test, is 7284f4af62c956a1a876e35a3b129e05bdf35c98. Its parent c15d0489d84782a369493603350ba240b62d858e identifies the earlier evaluation tables in receipts/evaluation-baselines.sha256. Do not place this packet or any review data in a researcher view.

## Check the packet and recreate the analysis

Use a clean Linux directory and a Python 3.11 environment outside the packet. The analysis used Python 3.11.14, NumPy 2.4.4 and latex2mathml 3.78.1. The supplied window check uses the system Python 3 with NumPy. Install GCC and G++ with OpenMP. For an offline machine, pre-stage the wheels. Run from the extracted root.

    python3 -IB repro/manifest.py
    python3 -m pip install numpy==2.4.4 latex2mathml==3.78.1
    python3 -B repro/rebuild.py
    OMP_NUM_THREADS=12 bash repro/cover.sh
    python3 -IB -OO repro/density.py | cmp - study/dens.json

The manifest checks every byte and the complete file set other than itself. Compare to the published revision or the separately published ZIP hash for authenticity. The main command repeats the two common prime-window computations, finite LCM exclusions, count and real endpoint checks, receipt checks, score reduction, resource and access tables, negative controls and HTML generation. The second command repeats the full independent 9.35 trillion range sieve and every reported bin minimum. The last command uses outward integer rounding to stress-test the density calculation at the submitted and weaker zero-free cutoffs. Keep build products, wheel caches and output files outside the extracted tree.

These operations recompute reductions and executable comparisons. They do not replace mathematical assessment, certify external theorems or reproduce sampled model outputs. Cumulative decisions use the recorded reviews, with reasoned overrides in study/decisions.json. The hash in study/rank.sha256 commits the comparison before the resource analysis. Unavailable values stay empty. Counts, fractional thresholds, open suprema and the integral constants are ordered in repro/counts.py, analyze.py and envelope.py. An unresolved interval order causes an error. The exact reviewer reports are the submitted assessments, with disagreements, not a claim that every remark in them is correct.

## Read an individual result

    python3 -IB repro/lookup.py fff944 4 list
    python3 -IB repro/lookup.py fff944 4 Proof.md
    python3 -IB repro/lookup.py fff944 4 A
    python3 -IB repro/lookup.py fff944 4 challenge
    python3 -IB repro/lookup.py fff944 4 decision
    python3 -IB repro/lookup.py fff944 4 calls

Use the displayed six-character alias, or the assignment ID, and rounds 1 through 4. Replace Proof.md with any listed file. L, R and A select the specialist report including all rounds. The final reader sees the manuscript and three prior reports. The first reads were separate. Files under study with suffix .json.gz are gzip-compressed UTF-8 JSON. In sources, dirs maps each full ID to four name-to-hash maps and objects holds the text by hash. Some generated binaries or large scratch files are represented by digest. A reviewed default run or a successful exit is not proof of the corresponding statement. Read the report and manuscript for the required parameters and domains. Treat all participant source as untrusted input.

## Recreate the frozen views

Use disposable clean checkouts. Pre-provision the pinned PDFs, model and tools before isolation. No participant was granted access to these provisioning commands. Hash failures on changed editions are intentional. The edition URLs and exact digests are in repro/catalogue.json and receipts. Supply a directory containing the named bytes to resolve a missing or changed upstream file. Bulk publisher PDFs are not redistributed. The original public PNT+ blueprint payload is in repro/original.json.gz, with its upstream license. The offline generator removes live actions and rebuilds the graph and searchable passages from those bytes.

    work=$(mktemp -d)
    git clone --branch exposure_test https://github.com/hs-chae/IEANTN_test.git "$work/seed"
    git -C "$work/seed" checkout --detach c15d0489d84782a369493603350ba240b62d858e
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
    unshare -Urn -- python3 -IB repro/materialize.py "$work/seed" "$work/upstream" "$work/staged" "$work/pdf"
    python3 -IB repro/audit_views.py "$work/staged"

The upstream and approved extended research editions coexist. Preserve file modes. The original extended-library reconstruction, Lean image inventory and package manifest live at the pinned study parent under EXPOSURE_BUILD_RECEIPTS. Use the pinned Lean 4.34.0-rc2 and Mathlib revisions in receipts/inputs.json. Prepare the package build trees under the seed's .lake/packages with the same package revisions as the astra63-demo/harness manifest, or supply an exact generic image via PINNED_IMAGE. Only the latter checks the entire image digest. See repro/offline.py for the exact paths. This is an environment-specific verification step on Linux with unprivileged user namespaces, the pinned Codex bubblewrap helper and rg, Ubuntu tool layout and NVCC installation. The binaries must be named bwrap and rg with the frozen SHA-256 digests. Pass their absolute paths. No model credentials are required to repeat the source builds or the numerical checks.

    python3 -IB repro/offline.py "$work/seed" "$work/staged" "$BWRAP" "$RG"
    python3 -IB repro/replay.py "$work/staged" fff944
    python3 -IB repro/targeted.py "$work/staged" "$work/check" fff944

The first command runs the isolation self-test and compiles the 378 upstream modules. The second reruns selected default entry points or, without a selector, the full recorded Python, C and C++ list. It prints actual exit status, output hashes and agreement. Default invocations include incomplete prototypes and programs requiring data or flags. The third replays the listed manuscript-specific commands under the sealed GPU launcher. Omit the alias to run all targeted groups. Use a compatible H100 at the configured PCI address and device minor, with CUDA 12.8. Time, busy errors, compiler diagnostics and hardware-dependent outputs may differ. Preserve the original records. All these runs write to fresh directories, never inside the packet.

The design directory and tools/freeze.py specify the exact hypotheses, prompts, checkpoints, seeding of pair order and common inputs. The archived controller in tools, reviewer prompts and launchers in review require a compatible host-side model service for any prospective study. Never mount the controller, its records or evaluation material into an agent. The provider exposed neither a reproducible sampling seed nor a weights digest. Session and output hashes document actual executions. Private transcripts, raw shell output, authentication state and unlicensed corpus bytes remain outside this release. See the report for the distinction between access evidence and actual mathematical use.

## Recheck the local Lean lemmas and the large LCM construction

Use the same staged environment as above. The commands compare the results with study/lemmas.json and study/lcm-check.json. The former checks two local lemmas and reports their axiom sets. Neither lemma proves a complete downstream theorem. The latter regenerates two witness streams in separate restricted directories and validates all blocks with independent integer arithmetic. Its only changes to the submitted search code are the two loop stops, 12,823,561 and 530,334,841, required by the joins. It supplies no accepted output to the search. Allow at least 15 minutes on comparable hardware. The standalone independent sieve and density run earlier in this guide are also part of the full numerical reproduction.

    python3 -IB -OO repro/lean_check.py "$work/staged"
    python3 -IB -OO repro/long_bridge.py "$work/staged"

If execution stops after generation, the first command below shows the saved directories. Use the two directory names from the printed bridge.py and continue.py records, in that order. The resume path checks the combined stream digest before recomputing the integer proof. The second execution during release was interrupted after both identical streams were written. It was resumed this way.

    ls -d "$work"/staged/compute/work/lcm-*
    python3 -IB -OO repro/long_bridge.py "$work/staged" --resume "$bridge_job" "$continue_job"

The independent finite replay establishes the numerical blocks. The analytic tail, proof of the test criterion, prime counting inputs and applications are mathematical arguments in the manuscripts and report. The employed numerical checks are ordinary computation under a compiler, runtime, API and hardware trust boundary. They are not source-first program verification.

## Evidence map

* study/runs.json.gz holds the primary receipts by full assignment. study/trace.json.gz has ordered call numbers with indices into names and hashes. study/scanout.json gives the digest and marker audit totals. study/scan-patterns.json records the exact patterns used on private outputs. The original raw outputs cannot be reconstructed from their hashes.
* study/fallback.json contains the two first-round mathematical messages used when Proof.md was absent. study/review-format.jsonl and failures.json retain the format and startup failures. study/reviews.json.gz and second.json.gz contain specialist and challenge assessments. Decisions are cumulative. The blocked field quotes an objection without adjudicating it.
* study/targeted and study/shared distinguish additional execution checks from earlier checks on the shared accelerator. study/replays.json records all recognized default entry points. Each researcher, filename and content digest contributes once, taking the last checkpoint with that content. The coverage includes simple relative paths with letters, numbers, dash, underscore, period and slash ending in .py, .cc, .cpp or .c. These are execution probes. They do not cover arbitrary auxiliary languages or infer required arguments.
* study/joint.json, profile.json, supplementary.jsonl, lcm-check.json and the related divisor files back the LCM tables. The crossing entry uses integer millionths. study/interval.json stores bounds in units of the reciprocal of its scale. study/audit.json concerns the exposition of this separate comparison. study/dens.json and transition.json support the zero-free sensitivity argument. The post-lock comparisons do not enter study/summary.json.

Treat staging and the extracted evidence packet separately. Keep the packet. After checking the receipts, delete only your own disposable staging directory and generated scratch data. No download or model call is used by the offline analysis.
