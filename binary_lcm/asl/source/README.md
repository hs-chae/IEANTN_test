# Arm source and decoder

The reference package is Arm's ordinary A64 ISA XML for Armv8.6-A, December 2019. Its internal ISA version is 31.05b and the shared pseudocode version is 2019-12_rc3_1. The tarball also contains a separate optimized tree. This extraction selects the ordinary tree, whose member prefix and exact file digests are recorded in [source-lock.json](source-lock.json). [Official archive](https://developer.arm.com/-/media/developer/products/architecture/armv8-a-architecture/2019-12/A64_ISA_xml_v86A-2019-12.tar.gz)

The copyright comments and `notice.xml` (LES-PRE-20349) identify Arm's proprietary terms and direct readers to applicable agreements. Replay obtains the archive from Arm or reads a local copy. Original files, ASL text, and generated tables stay in the working cache. This repository contains the extraction code, identifiers, hashes, and mathematical checks. Its own license applies to the project's contributions.

From the repository root:

```bash
python3 binary_lcm/asl/source/prepare.py --out binary_lcm/.build/arm-source
python3 binary_lcm/asl/source/check_negatives.py --out binary_lcm/.build/arm-source
```

For an offline replay add `--archive /path/to/A64_ISA_xml_v86A-2019-12.tar.gz` to the first command. The tarball must hash to `723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65`.

## Byte and symbol evidence

* `xml/` preserves the bytes of each selected tar member. `source-lock.json` pins the release, members and derived artifacts. Unknown archive contents or a changed projection fail replay.
* `decodes.json` starts from the 164 ELF bytes consumed by the existing image proof. It records the hierarchy route, encoding identifier, instruction page, and every named page field for each of the 41 sites. Selection walks all root siblings, all siblings in the reached group, and all competing rows of its class table, including unallocated and extension alternatives. Ambiguity fails. It checks the page diagram and encoding-specific boxes. For this image, all parenthesized reserved bits have their recommended value. All 16 selected rows are independent of an `arch_version` predicate.
* `source-closure.json` provides file, byte offset, byte length, raw XML digest and decoded text digest for 33 Decode/Postdecode/Execute passages and 274 reachable shared bodies. XML offsets refer to complete `pstext` elements, including markup. Text is XML character content with entity/line-ending processing. The graph follows every Arm XML symbol cross-link and groups overloaded definitions/accessor pairs as published. All encountered cross-links resolve. This is a conservative *syntactic* closure. Untagged built-ins, architectural state/implementation-defined primitives, fetch/retirement and runtime branch reachability require separate semantics.
* `ASL/DecodeTables.lean` contains closed tables plus a kernel proof relating each distinct source guard spelling and bit position to its mask. `ASL/DecodeSource.lean` contains the unabridged Decode and Postdecode character content by file. Both must be regenerated beside the checked-in Lean modules.

## Exact interpretation boundary

The tar and XML readers provide file I/O and physical XML decoding. Each view includes the full original document string. Each node records the original byte span, attributes, mixed character content and the complete ordered list of children wherever the recipient inspects it. Unopened descendants retain their full raw spans, and traversal into one fails. A separate byte-offset parser locates the spans. Re-parsing each span verifies its element identity, contents, and child headers before it is emitted.

Lean independently walks the XML hierarchy, class table, selected page and instruction diagram. It reads the XML bit-cell syntax, discovers every competing row at each visited level, checks that the class supplies the selected page without a feature predicate, and processes encoding-specific constraints on the selected page. The generated cache carries checked whole-table equality certificates; dropping an unmatched sibling changes the table certificate. The XML library's physical decoding of bytes and attributes remains a host interface. The path and operand selection is defined in Lean.

`BinaryLCM.ASL.XMLChecks.all_sites` connects the document decoder with the compiled decoding table for all 41 sites. `BinaryLCM.ASL.decoded_image_agrees` compares the recovered operands with the application's instruction objects. `Local.all_decode_parameters` verifies the full environment obtained by executing the selected Decode/Postdecode procedures, including the register-offset store's postdecode. The per-site proof re-evaluates the complete source under a fuel bound and proves normal termination in the small-step relation. A case with no matching arm fails under the ASL0 implicit unreachable default. Unsupported expressions, undefined instructions, and failed local reads also prevent successful evaluation. [Independent ASL0 parser, case rule](https://github.com/herd/herdtools7/blob/6ec92b062e4fccd1e38317fe87ac90fc92fdab6b/asllib/Parser0.mly#L733)

The mixed-content selector walks nested `ps_section`, `ps`, and `pstext` elements. It includes hyperlink text and trailing characters in document order. `DecodeSourceChecks` certifies the Decode/Postdecode and Execute inputs, `DecodeLaneBindings` binds the integer, store, and branch lanes to the same Execute inputs, and `DecodeSharedBindings` resolves the selected shared inputs over the full symbol registry. There are 904 candidate shared bodies in this release. The cache expands 274 transitively referenced bodies. The parameterized library condition `SharedBindings.Resolves` checks each interpreted helper against its unique XML body. The official-library proof supplies it, and removing a required symbol prevents resolution. Hashes, the XML-selection proofs, and the semantics of the chosen bodies answer different questions.

The compositional decoder endpoint is `BinaryLCM.ASL.xml_decode_parameters` in `ASL/DecodeEndpoint.lean`. The code's architecture-level Execute bodies, implicit PC progression, memory and system behavior require the further proofs described in the enclosing report.
