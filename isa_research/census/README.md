# Original DeepMind decoder census

The native worker calls the exported Lean compiler function for the pinned
`Arm64.decode` once on every unsigned 32-bit input, in 256 disjoint ranges
of 2^24 words. The runtime initializes the original module and all its imports.
Every input fits an inline Lean Nat on the required 64-bit host. Each result is
checked for the original Option constructor, and the worker releases it after
recording the instruction constructor tag. The dispatcher built from the broad
inventory only chooses the output bucket.

## Replay

Build the upstream `arm64-semantics/Arm64` at
`72cffaefbd014bdc9dea1765251eb851cf02914a` with the pinned Lean 4.34.0-rc2.
The build must include the module shared libraries and the generated decoder C
source. The wrapper records their SHA-256 digests. From this directory run

```sh
python3 run.py --dm /tmp/lcm-isa-upstream-1212 --jobs 16 --output /tmp/dm-census-replay
python3 verify.py /tmp/dm-census-replay
```

The driver joins every worker, compares fresh source-row totals against the prior
282-cell static partition, and validates the archive bit-by-bit at all existing
high-level Lean control words. The preflight also checks their AST tags against
the independently recorded Lean AST strings. The pool concurrency only changes
elapsed time; files are assembled in numerical word order. A fresh replay's raw
bitmap, shard digests and count tables should agree exactly.

`results/acceptance.bin.gz` is the complete original executable's Boolean output.
After decompression, word `w` is accepted precisely when bit `w % 8` in byte
`w // 8` is set, with the least significant bit numbered zero.
`results/shards.tsv` gives all 256 raw 2-MiB block hashes and totals.
`results/counts.tsv` is the sparse three-dimensional table of mask-row pair and
decoder result (all missing combinations have count zero). `results/ast.tsv`
lists all original instruction constructors, including any that are never returned.
`results/summary.json` records input provenance, hash and timing.

The separate Python verifier reconstructs a reduced Boolean decision diagram
directly from the archived bitmap, enumerates the source-mask conditions in
priority order, and recounts every joint occupancy and acceptance cardinality.
It also counts set bits independently in each raw block. The census records
actual behavior of the pinned compiled decoder; the bucket labels describe
outer source masks, not accepted operations in the other decoder. These checks
give no claim about execution semantics, conformance to Arm, or the other
decoder's own acceptance.
