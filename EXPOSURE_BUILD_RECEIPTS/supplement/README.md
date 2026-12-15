# Separate reference replays after the input freeze

The researcher export and the comparison baseline remain fixed at the parent commit f5ef4c862b34b19df6367c706ad7bbab8df13677. Both replays concern inherited, withheld mathematics. Neither counts as a research discovery.

* The packed sieve rebuild covers 549 locked modules and one audit, including the three roots in [PackedSieveResult](../../Solutions/RamanujanSourcePV.v1/RamanujanPV/PackedSieveResult.lean). The source bindings and strict gap greater than 501,901 hold for every real argument from 38,358,837,683 inclusive to 38,359,837,684 exclusive. The full frontend took 10,683.81 seconds. The Lean stage recorded 32,377,458,688 bytes of maximum single-worker RSS and 50,898,104,320 bytes of observed peak owned storage.
* The analytic rebuild covers 673 modules and one audit. Its four roots include [the six trillion margin](../../Solutions/RamanujanSourcePV.v1/RamanujanPV/CoupledLargeMargin.lean#L136-L181). The gap exceeds six trillion from 1,250,000,000,000 inclusive under the 25 inputs listed there, including QRH, density and finite-height estimates. The global assembly theorem still takes the missing finite certificate as an argument. Elapsed time was 10,195.18 seconds. The maximum single-worker RSS was 11,867,684,864 bytes and observed peak owned storage was 50,901,041,152 bytes.

The selected roots reported propext, Classical.choice and Quot.sound only. Both runs reported zero OOM events. The measurements are per replay, with no simultaneous aggregate RSS claim. The missing Lean coverage between 38,359,837,684 and 1,250,000,000,000 remains open in these chains. Ordinary runs of other programs do not fill that proof obligation.

The checks preserve the inherited source-level contracts. They do not establish machine-code identity, verify the compiler, runtime, operating system or hardware, or prove the 25 mathematical hypotheses. The replay uses the dependency packages prepared by the parent guide and no old application objects.

## Reproduce

Follow the [parent guide](../README.md) through the init, ram-init, analytic and packed stages, with Python 3.11 or later and fresh scratch. Run the following from that shell after each corresponding successful build.

```sh
python3 -I -B -OO "$S/supplement/coupled_record.py" "$W/run/ram-coupled1" "$W/run/new-analytic.json.gz"
python3 -I -B -OO "$S/supplement/packed_record.py" "$W/run/ram-packed1" "$W/run/new-packed.json.gz"
```

The validators rehash each input, object, output, error and resource log, reject incomplete builds and check the printed axiom sets. Compare the root names, assumptions, module identities and locked source hashes. New paths, object bytes, generated audit names, logs and resource observations can vary. The archived gzip hashes identify the recorded executions.

```text
ca03f718b19ce9da0979b31d05be015580ff4392536eedb0ded8cff756f4f874  analytic-replay.json.gz
95ba6ea6b91e1b41360bbdeff62fe8452fb0d4fb2a140adab43ba197eb21c4ff  packed-replay.json.gz
```

## Rebuilding the prepared interfaces

All seven jobs in the [combined build script](../mixbuild.sh) returned successfully in 2 h 37 min 14 s. GNU time reported 37,083,376 KiB maximum RSS. Lake can reuse dependencies in this disposable worktree. A direct audit after the build recorded [the types and axioms](types.md) of 53 entries, representing 52 distinct theorem names. One Dudek–Platt export is also present through Phase2Solution. The 513 axiom lines emitted by the build itself also list only the standard three axioms. The [receipt](mixed-replay.json) distinguishes those lines from the selected direct checks.

The audit covers both LCM solutions, the 7 and 18 direct theorems of PropagationSolution and Phase2Solution respectively, the two Dudek–Platt numerical exports and 24 theorems in the four Table4Evolution kernel modules. It does not remove mathematical inputs such as the Dusart prime interval theorem or certify all related source programs.

In the original-result and mixed-file procedure of the [parent guide](../README.md), capture the combined build before invoking the direct checks. Use a fresh audit destination.

```sh
set -eu
(cd "$W/originals" && bash "$S/mixbuild.sh") > "$W/combined-build.log"
python3 -I -B -OO "$S/supplement/mix_axioms.py" "$W/originals" "$W/consumer-audit" "$W/combined-build.log"
```

Job counts, emitted messages, timing, log and object hashes may vary. Compare all listed types and roots, and inspect any extra dependencies. The input freeze remains unchanged.

The [source-linked vector replay](vector/README.md) rebuilds the 4,057-module base, 429-module extension and 118 linked modules, then compares all four conclusion types in independent Lean environments.
