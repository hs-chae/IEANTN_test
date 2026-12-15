# Rebuild the source-linked prime number estimates

This is an additional replay of the inherited SourceVectorPNT.v1 package. It leaves the experiment's inputs unchanged. Consult [the four statements](../../../Solutions/SourceVectorPNT.v1/Core/IEANTN/Nodes/SourceVectorPNT/v1/Conclusions.lean) and [the Lean consumer](../../../Solutions/SourceVectorPNT.v1/Solution.lean) for their exact types and fourteen mathematical hypotheses. The two fixed conclusions bound the normalized prime counting and Chebyshev errors by 0.008732871 x⁻¹⁄⁸ for x ≥ exp(300). Two more conclusions supply the onset profiles. This result does not establish new LCM or Ramanujan inequalities.

## Clean checkout

Use an x86-64 Ubuntu 22.04 environment with Python 3.11, GNU time, git, curl, dpkg-deb, the standard C++ build headers and tools, unshare and a recent bubblewrap supporting --disable-userns. Nested unprivileged user namespaces and network isolation must work. Place the checkout, generic libraries, Python and scratch under paths that can be mounted separately, outside /tmp. The launcher creates an empty private /tmp during the append. The observed bubblewrap SHA-256 was 512b7d47b27de10e13e86525a03d43c1a85422021b013bb15dc6384ae51f6425. The environment check pins Lean 4.34.0-rc2 (6a10ac8c22beadecabdbb0919c2b50214762f91d), its Clang, Mathlib (71a80585ee495fc24472fd0eaffc89d94e4fd8d6) and the generic dependencies. Obtain the toolchain via elan. Start in the repository root and select a new scratch location.

```sh
set -eu
N=$PWD
R="$N/EXPOSURE_BUILD_RECEIPTS/supplement/vector"
W="$HOME/ieantn-vector-replay"
test ! -e "$W"
lake exe cache get
python3.11 -I -B "$R/vector_stages.py" prepare "$N" "$W"
python3.11 -I -B "$R/vector_stages.py" base "$N" "$W"
python3.11 -I -B "$R/vector_stages.py" append "$N" "$W"
python3.11 -I -B "$R/vector_stages.py" probe "$N" "$W" --audit-built "$W/append/replay"
python3.11 -I -B "$R/vector_evidence.py" "$W/vector" "$W/fresh4057" "$W/append/replay" --pilot "$W/pilot.stdout" --out "$W/evidence.json"
```

The first stage materializes all 8,153 files, including the 7,475 shared files, using the existing assembler and the package lock. It obtains three specific Ubuntu 2.38-4ubuntu2.12 packages by SHA-256. For offline preparation supply --debs with the containing directory. Use --packages and --toolchain for a separate cache and Lean installation, and --bwrap with a full path if needed. The linker and its two libraries appear only in private mounts. The launcher never installs them on the host. A probe by itself checks the pins and initial inputs.

The base stage builds 4,057 modules with the original eight-worker recipe. The append uses MomentPNT's supported --base-run option. A generated wrapper outside the solution redirects the package path, passes the base and records the stage split. Its patch is saved beside the replay. The parent validates every base object, source identity and receipt before use and repeats the check after the 429-module extension. The last phase builds the vector extension and checks each of the four types against its independent Lean environment. The validator reads the source locks, object banks, logs, program outputs, extension audits, type comparisons and axiom lists. Compare source identities, output hashes, theorem names, types and axiom sets with the supplied receipt. Paths, times, process measurements, compiled objects and combined receipt hashes can vary across machines. No random seed is used.

## What the replay establishes

The package regenerates the numerical proposals and matches them against the proved words. It builds and runs the pinned source entries, checks complete output bytes and links the source algorithms through their modeled arithmetic, output and return behavior to the four conclusions. A native byte comparison is only one check in this chain. Read the materialized solution's README, SOURCE_REGISTRY.json, source semantics and Solution.lean for the contracts. Lean checks the mathematical implications under the named inputs. The build relies on the generic compiler and linker, headers, runtime, OS and successful I/O contracts, and hardware. It makes no binary refinement or universal I/O success claim.

Each stage records the maximum resident set size of an individual measured command. This does not measure simultaneous memory for the whole worker group. Time for the final stage can include its parent. Avoid summing nested timings.


## Observed replay

All four theorem types matched. Each declaration depends only on propext, Classical.choice and Quot.sound. SourceVectorPNT is an inherited conditional result. This supplement was added after the worker export and does not affect the experiment.

| Stage | Fresh Lean modules | Audited declarations | Seconds | Largest command RSS in KiB |
|---|---:|---:|---:|---:|
| Base | 4,057 | 12,234 | 24,095.94 | 28,167,968 |
| First moment | 429 | 2,835 | 3,111.85 | 12,922,552 |
| Vector including first moment time | 118 | 922 extension checks and four final roots | 5,156.18 | 16,070,280 |

We reused the completed source-built 4,057 stage via the adapter's `--resume SOURCE ENV BASE` arguments after a host linker change. The append used a private read-only overlay with the package's pinned Ubuntu linker. An earlier attempt also lacked the compiler directory on PATH at the independent type check. We repeated the complete append and both type environments. The supplied receipt records this last run. The base ran on the host. The append and separate probe ran with isolated networking. The 118 linked module names are pinned as a set in the validator.

The package also lists SynergyVectorC300.Pilot.execution. This one-row example is outside Solution's imports. The probe checks it separately using the same object bank and verifies its printed axioms. Repeating the probe requires a new output location for pilot.stdout or moving the existing file aside. The four 98,432-byte program outputs and their source and binary identities are in evidence.json. Validation under Python's ordinary, -O and -OO modes gave identical output on the same build.
