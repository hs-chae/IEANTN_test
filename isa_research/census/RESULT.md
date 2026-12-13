# Exhaustive original DeepMind A64 decode

The pinned original DeepMind decoder accepted **1,301,727,691** of **4,294,967,296**
words (30.3082096%) and rejected **2,993,239,605**. Every one of its 104 top-level
instruction constructors was produced. Of the 282 outer joint source-mask cells,
187 were wholly accepted, 89 were mixed, and six were wholly rejected by DeepMind.
The 16 joined workers made one real decoder call per word in 136.1 seconds.
Bitmap construction and checks completed at 138.48 seconds on this host.

The full 512-MiB bitset SHA-256 is
`025f883b07ecb6c5ba13d03d478b97cb5e91cd0743cd79b8813ea0ca7c1e8773`.
The second implementation rebuilt a 3,324-node ordered Boolean decision diagram
from that bitset and independently counted acceptance and occupancy in all 282
mask cells. All counts matched. The C ABI wrapper also matched all 7,692
pre-existing high-level Lean positive and negative decoder probes, including
every corresponding positive constructor tag.

The author and recount implementation author are both the Codex census agent.
The evidence is exhaustive compiled-original decoder execution, with an archived
word-level result and an independent algorithmic recount by the same author.
The remaining distinction is between compiled behavior and a Lean universal
proof of the decoder predicate, and between instruction decoding and actual
execution semantics. Original HOL acceptance is a separate result. See
`results/pairs.tsv` for per-cell totals and `README.md` for replay instructions.
