# Reading and reproducing the comparison

Open the [single offline report](../REPORT.html) for the mathematical statements, assumptions, methods, failures, and interpretation. The frozen [protocol](../PROTOCOL.md) defines the two-round primary comparison, matched replacement, masking, and timing policy. This directory is the analysis data. Do not give it to researchers in a fresh study.

## Commands

From this directory use stock Python 3.11 or later.

~~~bash
python3 -IB analyze.py
python3 -IB -O analyze.py
python3 -IB -OO analyze.py
python3 -IB analyze.py --show
~~~

The first three commands recalculate and compare all reported study statistics with summary.json. The last prints the full numerical breakdown without mutating files. Check the distribution hashes from the parent directory first. The analysis is a deterministic transformation of recorded data. No Python package, online lookup or model is needed. To regenerate the numerical proof tables, run the separate parent README commands. New model sessions are stochastic and cannot reproduce a private transcript bit for bit.

## Population and units

* In a trajectory ID the first character L or R denotes the LCM or Ramanujan problem, the digit is the matched replicate, U or R is the mathematical regime, and NL or NE denotes papers only or the network. The schedule's global block 4 is the second LCM replicate. Only that position is replaced and only in the revision analysis.
* The primary.csv and revision.csv rows specify which claim supports each score. They are analysis annotations. The rank is the contiguous positive-margin earliest-start classification, which need not coincide with the rank through which every constant is sharp. Positive and unit name the exact strict whole-real-ray claims. Blank unit means no such full-ray endpoint. A finite verdict alone never qualifies. The four paired contrasts are differences within the matched blocks. Interaction is network gain with RH minus network gain without RH. The original revision sensitivity excludes the entire interrupted block.
* snapshots.json records all preserved checkpoints, including the first partial packet, three unmatched revision seals, and three seals of the failed first replacement. Its model checks come from the session receipts. It carries the sealed input, packet, action and verdict digests. The public cohort keys do not expose session IDs. The session start and wall time are cumulative and include administrative waits between stages. Tool calls, requests, network mentions, output tokens, CPU and peak RSS are cumulative. Compute and academic elapsed seconds are per round. Launcher CPU seconds and peak KiB can miss process descendants inside the isolate. No claim of complete resource accounting for nested processes is intended. There was no experimental 4 GiB restriction.
* claims.json contains the mathematical records and source artifact digests. Join on cohort, code, round, and claim_id. A claim ID can refer to a different revision later. math_sha256 covers the canonical JSON statement, assumptions, domain and inequality. A self-reported status is distinct from reviews. The reader should expect different notation, including plain-text formulas as originally supplied by researchers in this machine-readable file. This is deliberately separate from the typeset report.
* Each assessment was blind to other submissions. The public votes are coded from the line for each claim ID. Supported and conditional both count as favorable at the exact stated premises. The handful of suffixed “read” labels concern evidence wording. A repair, an incorrect result, or an unresolved reading is never counted as favorable. For repeated lines, the first claim-specific label governs. These votes do not constitute Lean verification. Packet votes can disagree with an individual claim's status, for example when additional prose requires correction.
* retrievals.json lists request digests, initial reply digests, bibliographic resolutions, PDF and extracted-text digests, edition information and metadata checks. Repeated acquisitions of one document can be separate deliveries. The assignment between requests and seats, raw query texts, external PDFs, raw private packets, prompts, and session transcripts are intentionally excluded from public distribution. The full experimental record remains preserved privately. No URLs other than academic sources are intended as evidence of retrieval. An archive metadata check establishes document identity, not a theorem's truth or relevance.
* A complete implication ordering on arbitrary input-sensitive functions is not supplied. Sharp statements, other valid regions, finite evidence and unresolved comparisons must be distinguished. The report gives exact common-coordinate comparisons and the follow-up proof rules. Earlier failures remain failures in their original stage. Supplementary work receives no score.

## Reuse and trust

The four-arm treatment bundles the analytic network and source-first program verification tools. Per-claim proof artifact paths are relative to the sealed submission, not the repository. The source and execution checks for the independently reconstructed results are distributed separately. No published follow-up uses a Lean axiom, an execution receipt or reviewed source as a substitute for the missing proof of source-to-semantics correspondence. These computations are conventional computational mathematics. No independent intervention identifies a separate causal effect of source-first verification.
