# Replaying the Arm-source LCM proof

From the repository root, run the following with the same pinned Lean toolchain, generic mathlib packages, and AArch64 emulator used in [the original replay](../README.md).

```sh
python3 binary_lcm/asl/verify.py
```

The command rebuilds the binary and historical proof, fetches the SHA-256-pinned Arm archive, extracts the selected source, compiles the new Lean files, checks their transitive proof axioms/dependencies, and runs the mutation checks. A local copy of the archive may be supplied with `--archive /path/to/A64_ISA_xml_v86A-2019-12.tar.gz`. On a non-Arm host, set `QEMU_AARCH64` to the emulator as in the baseline. The unchanged pinned DeepMind source and generic package cache can be supplied through `UPSTREAM_DIR` and `LCM_PACKAGE_DIR`.

If the original replay has just passed in the same checkout, `--reuse-baseline` reuses that underlying proof. The ASL modules are rebuilt from source in a fresh directory on every invocation. `--out` selects an empty directory and `--jobs` controls the number of concurrent Lean modules. The replay records individual timings, a type/axiom/dependency listing, and individual positive/negative controls under that directory. Arm's downloaded archive, XML content, and derived literal source are local build inputs. A conservative transitive reference list with source offsets and individual hashes is generated as `source/source-closure.json` in each replay.

The [coverage table](coverage.csv) maps every instruction to its fields, Arm file and relevant Lean step proof. [The result](RESULT.md) states the exact claim, platform boundary, and replay evidence. [Primary sources](PRIMARY_SOURCES.md), [arithmetic semantics](ARITHMETIC.md), and [the platform review](PLATFORM_REVIEW.md) describe the adopted language and architecture foundations.
