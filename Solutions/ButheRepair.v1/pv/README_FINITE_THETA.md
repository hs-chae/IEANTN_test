# Verified finite theta replacement

The actual replacement C program `buthe_theta_cells.c` has a complete fixed-input source-first proof on integers2 through12000 and transfers its results to every real point in the stated intervals. It replaces the old all-real claim locally; it does not reverify Büthe’s zero data or table through10¹⁹. The original C programs and historical results remain unchanged.

The public Lean API is `ButheRepair.ThetaPV.SourceAPI`. `actual_output` packages independent character/grammar/AST correspondence, actual C initialization and modeled main output, all126 checked source-execution chunks, the exact prime and logarithm specifications, and seven mathematical contracts. It proves x−θ(x)≤1.95√x for1427≤x<12001; x−θ(x)≤1.96363√x for1423≤x<12001; and n−θ(n−1)≤2.1√n for prime1000≤n≤12000. Four absolute bounds for Lee–Nosal use retained-state kernel postprocessing:1.79 on[2657,3000),1.82 on[3000,3200),1.90 on[3200,3400), and1.95 on[3400,12000]. All selected roots use only propext, Classical.choice and Quot.sound. No native numerical execution axiom, new axiom, numerical premise or sorry is used.

The C source reuses the previous finite-psi14-term fixed-point logarithm and prime-power classification helpers. It counts a prime exactly when the source classifier returns its own input. The stream retains lower logarithm sum and prime count. The width896 per log at scale10⁹ is formally proved; every real argument is handled by its exact floor cell and a normalized right-endpoint theorem. Prime left limits use the state before the prime jump. This is a replacement implementation, not an attribution of a cause to Büthe’s unavailable original finite code.

Regenerate the source frontend with the unchanged `Solutions/RHFrontier.v1/pv/generate_frontend.py`, stemButheTheta, namespaceButheRepair.ThetaPV. Regenerate the126 numerical proof proposals with `generate_theta_trace.py --out FRESH_DIR`, and the four retained-state postprocessing shards with `generate_theta_post.py --traces TRACE_DIR --out FRESH_DIR`. These are untrusted proposal generators: their Lean files must be compiled against the pinned generic context, and the final `ButheThetaTrustAudit` must pass. Actual normal/-O/-OO runs reproduced all133 generated Lean byte identities and the prefix CSV; strict provenance validation and nine malformed-input/CLI controls passed in all three modes. The orchestrator’s clean-environment whole-campaign reproduction guide supplies the final generic dependency bootstrap and full source build order.

The successful executable prints exactly `0` followed by LF. Main also returns exitstatus0 when the numerical checker reports a failing cell: changing the1.95 onset to1423 prints1426 with exitstatus0 in all four actual C builds. Reproduction must check the printed word, not merely the process status. O0/O2/O3 and UBSan builds of the accepted source printed0.

Trusted infrastructure remains the pinned Lean kernel/generic libraries and the agreed restricted scalar-C semantic interpretation, ordinary C compiler/runtime, successful unsigned decimal printf contract, OS and hardware. The checked model rejects unsigned overflow, underflow and zero division on accepted execution paths; all application variables are initialized and scoped explicitly. The source program has no arrays or dynamic allocation. No full ISO-C/verified-compiler/physical-register proof is claimed. Source correspondence is an independent grammar relation, not just equality of two token lists. Kernel-only postprocessing and physical diagnostic runs are reported separately from the actual source-execution proof.

The separate `moments/prime_block_moment.c` implementation now has complete
boolean-primality, checked execution, loop correctness and generic
execution-adequacy proofs. `integration/ThetaBlockSource.lean` consumes its
source-linked count/moment outputs and the source-linked endpoint logarithms.
The105 all-real grid modules then feed `ThetaFinite.lean` and `ThetaGlobal.lean`.
The completed source-cold application build checks this entire finite chain
through10⁷, including every13,398 block fact. The extension does not reverify the
literature's original high-range zero-sum computations.

## Source-first extensions completed after the initial milestone

The original C program and its original proof receipts remain unchanged. The
supplemental `ButheThetaSignedSourceAPI.lean` consumes the same retained actual C
prefix states, with new kernel-only postchecks. It proves, for every real
`1000 <= x < 12001`, `0.05*sqrt(x) <= x-theta(x)`. For every prime
`1000 <= p <= 12000`, it proves `p-theta(p-1) <= 2.09*sqrt(p)`, hence the genuinely
strict `p-theta(p-1) < 2.1*sqrt(p)`. This resolves the strict Fan interface without
claiming the false uniform prime-left coefficient2.0. The postchecks use the next
cell's square root for the lower bound, so there is no endpoint gap.

Actual receipts are `finite/signed-checks-work-v1/RESULT.json` (all126 checks),
`signed-assembly-work-v1/RESULT.json`, `signed-consumer-work-v1/RESULT.json`, and
`signed-audit-work-v1/RESULT.json` (all4API roots consume all126 original C leaves
and all126 new postchecks). Only standard axioms occur; no native execution axiom,
sorry or false literature theta node is introduced.

The separate source-first `moments/prime_block_moment.c` counts primes and sums
prime values over blocks of at most1024, through the inclusive endpoint10^7. Its
actual C correctness, checked uint64 execution and generic finite-derivation
adequacy are proved in `moments/lean/`; see `moments/README.md`. This new boolean
trial-division algorithm is explicitly distinguished from the unchanged original
12k prime-power classifier. Its13,398 actual compiled outputs matched the frozen
block grid in four builds. Kernel-only packed bank facts and chord arithmetic are
identified as such; neither is relabeled as source-first PV without the C chain.

`verify_source_extensions.py` strictly rechecks exact literal C bytes, all proof
source/object/log hashes,194 selected positive import modules, complete physical
outputs and both formal closure audits. It passes normally and under Python-O
and-OO. `reproduce_source_extensions.py --study STUDY --out FRESH_DIRECTORY`
regenerates9 exact Lean proposals, source-compiles17 extension modules, runs the
provenance gate and negative CLI controls, and replays every physical output in
four builds, independently in all three Python modes. It uses explicitly pinned
same-study generic/12k/packed dependencies. For a clean application rebuild use
[the full reproduction guide](../reproduction/README_FULL_REBUILD.md) and the
public `reproduce_all_v2.py` master; its final map also includes the18 canonical
Solution wrappers and their exact-type/dependency audit. Place FRESH_DIRECTORY inside the resource
guard's actual workspace, for example WORKSPACE/output.

No large prime lists, per-prime certificate arrays or scratch data are generated
by these extensions. The retained scripts, small streamed outputs, source
snapshots, proof objects and receipts are evidence; no unrelated workspace or
original input is a cleanup target.
