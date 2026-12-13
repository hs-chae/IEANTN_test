# Reproduce the ISA campaign

The Python runner uses the repository-pinned Lean 4.34.0-rc2, a cache of dependencies from lake-manifest.json, the December 2019 official Arm XML tarball, original DeepMind and s2n Git checkouts and a built, pinned HOL Light. Start with an empty RUN output directory. Set these paths for the host and run the following single command from the repository root.

```sh
python3 isa_research/verify.py --archive "$ARM_XML_ARCHIVE" --dm "$DM_CHECKOUT" --sb "$S2N_CHECKOUT" --hol "$HOL_LIGHT_CHECKOUT" --out "$RUN" --jobs 8
```

The archive SHA is 723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65. The ordinary release supplies the architecture for the LCM proof. The wider decoder inventory also records one name shipped only in the archive’s optimized directory, dfb_dsb.xml. No Arm XML files are stored in this branch. [Official archive](https://developer.arm.com/-/media/developer/products/architecture/armv8-a-architecture/2019-12/A64_ISA_xml_v86A-2019-12.tar.gz).

Set LCM_PACKAGE_DIR to the directory of the built, pinned Lake packages if they live outside this checkout. The baseline uses QEMU_AARCH64 when AArch64 user-mode emulation is needed and can use the three LCM_ASLI_SOURCE, LCM_ASLI_Z3LIB and LCM_HERDTOOLS_SOURCE caches described in binary_lcm/asl_language. The original HOL runtime must have its OCaml/Camlp5 build environment enabled. isa_research/hol/README.md records its setup. The strict FP inventory tool uses libLLVM-15 for diagnostic mnemonics. The Lean proof uses the ELF bytes.

For a previously completed predecessor replay, pass --predecessor followed by its output directory. The runner checks its required stages and Git source identities. Use --part for a focused replay. The fresh and transfer stages accept only the kernel-checked application and its mathematical consumer. The broad stage runs independent original decoder probes, source-mask analysis, disagreement controls and original equations. The fully native HOL stage runs inside HOL Light. The entirely separate all-word decoder census retains compressed membership data, native auxiliary-object hashes, timing and an independent per-mask recount.

The orchestration runner logs each command separately, fails on a mismatch and writes receipt.json. The higher-level compiled caches are convenient dependencies. The independent implementation, math roots and all campaign-owned modules being audited are rebuilt from source. Built products and licensed archive contents go in the external output directory or ignored Lake build paths. Historical binary, code and mathematical source files are unchanged across the branch.

The floating-point routes rebuild the independent fixed-image proofs, the scalar process-entry certificate and all 46 of its modules, then compare direct original DeepMind runs for both ν builds and the three FFTW builds. The native HOL gate reads the actual folded and strict ν ELF images. Its 412 supplemental direct proofs check the otherwise-symbolic memory projections. The original DeepMind vector-FMUL exception and genuine source mutations are replayed at their own kernel gates. The optional QEMU process check and required initial-state values are documented in fp_process/README.md.
