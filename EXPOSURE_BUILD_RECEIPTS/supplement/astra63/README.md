# Astra 6.3 paired exposure study

[Download the standalone HTML report](IEANTN-Astra63.html) and open the file locally. It contains the mathematical statements, comparison, individual review decisions, follow-up results, remaining assumptions and checksums. The study is sealed after an external interruption, with 18 matched checkpoints and no exhaustion claim.

The network treatment retained the original LCM and Dudek–Platt results and excluded the stronger solutions. Its inputs are the frozen worker export from [f5ef4c86](https://github.com/hs-chae/IEANTN_test/tree/f5ef4c862b34b19df6367c706ad7bbab8df13677). See the [original input policy](../../../EXPOSURE_INPUT_POLICY.json), [reconstruction guide](../../frozen/README.md) and [separate source-first verification receipts](../README.md). The report and the extra calculations are outside that exposure. Reconstruct the frozen export before any new trial. Never use this checkout as a researcher mount.

## Evidence integrity

The complete proof packets and referee assessments are distributed separately to the study owner. No private conversations, paper copies, work directories or authentication material belong in this repository. The release record pins the complete archive, each of its four parts and its manifest.

Run the read-only integrity check below with Python 3.11+ from this directory. Supply a directory containing either the complete file or all four numbered parts. If both are present, the tool checks both. It reads the bytes directly without extracting or running any program from the bundle.

```sh
python3.11 -I -B -OO verify_release.py /path/to/downloads
```

For the split form, in a fresh directory holding the four numbered parts, run

```sh
set -eu
cat Astra63.tar.xz.00[1-4] > Astra63.tar.xz
echo '07dc1614ac2aab8628986823959098446dcc1b427816db77fd0ff6c132e6a10d  Astra63.tar.xz' | sha256sum -c -
tar -xJf Astra63.tar.xz
cd Astra63
python3.11 -I -B -OO verify_study.py
```

Follow READ_STUDY.md inside the extraction to restore the papers, replay the two LCM searches in separate offline workspaces, regenerate seven anchor rows and all tail blocks, query the exact endpoints, and rebuild the Ramanujan calculations. Keep the normal, -O and -OO comparisons. The private archive preserves original submissions and separate amendments. Its 120 assessments concern 36 original versions, 14 amendments and 10 versions of subsequent work, including a withdrawn calculation. Records overlap across rounds.

A reproducible transcript establishes what was computed. The written proof still has to justify completeness, inequalities between the evaluated points, and the infinite tails. None of the discoveries is counted as a new Lean proof or a source-first verification. No mathematical node, hypothesis, earlier numerical solution or frozen input was changed by this study report.

See [the fresh extraction record](reproduction.json) for the output comparisons from the distributed archive. The LCM runs used separate offline work directories. The finite Ramanujan sieve and bridge were rebuilt from their coordinator sources with the pinned package hashes in their scripts. Numerical coincidences above the specified cutoffs have no role in the review status.
