# B29 finite ψ: a kernel-only numerical result

This package reproduces both exact all-real conclusions:

- |ψ(x)−x|≤0.803235√x for17≤x<16384.
- |ψ(x)−x|≤0.8√x for17≤x<16384 with floor(x)≠1422.

This is **kernel-only numerical verification**, not source-first program verification. The new numerical program is written in Lean; there is no claimed verified C/C++/CUDA implementation. Final roots have only propext, Classical.choice and Quot.sound. The original controlled-exposure censoring outcome remains unchanged; this is supplemental verification.

`archive/*.lean.source` preserves all seven original locked source files byte-for-byte. `lean/*.lean` prepends only the required copyright/license header. `SOURCES.json` specifies the exact original/derived hashes, header and import order. The driver proves this byte relationship before compiling. Three additional generic arithmetic/logarithm helpers are compiled from current pinned repository sources; no old numerical answer or application object is reused. `B29SourceFinal.lean` connects the two accepted final statements to the actual finite computations. The original Sharp file is replayed to preserve the locked source collection; this package does not conduct a new optimality investigation.

From a clean Linux checkout, install the exact Lean4.34.0-rc2 toolchain. The existing generic bootstrap fetches the eight pinned generic source/library dependencies; it does not import application objects:

```sh
python3 Solutions/RH080Next.v1/reproduction/bootstrap_context.py --fetch --workspace /absolute/owned/generic --output /absolute/owned/context.json
python3 Solutions/RHFrontier.v1/pnt/b29/reproduce.py --context /absolute/owned/context.json --out /absolute/owned/b29-replay
python3 Solutions/RHFrontier.v1/pnt/b29/test_cli.py --context /absolute/owned/context.json --out /absolute/owned/b29-cli-fixtures
```

Every output directory must be fresh. The first bootstrap command needs network access for the pinned generic dependencies; the numerical replay itself is offline once that context exists. Supply `--compiler` to the bootstrap if the exact pinned compiler is not on PATH. Use an experiment-owned external resource guard; the actual replay used four CPUs,64GiB/no swap and no OOM. A4GiB restriction is inappropriate: measured peak individual compiler RSS was18,319,816KiB. A systemd user service can apply MemoryMax=64G,MemorySwapMax=0 and CPUQuota=400%; preserve resources for the host.

The actual public clean replay compiled eleven sources in332.823s, produced two final Std3 roots, and reused no application objects. `REPLAY_RECEIPT.json` records source hashes, exact commands, disk use, supervisor and twelve actual normal/-O/-OO CLI fixtures. Compiler RSS and sampled aggregate RAM are labelled separately; an exact instantaneous cgroup peak was unavailable. Acceptance never uses Python assert or __debug__.

The downstream theta consumer is `../B29Theta.lean` with `../FinitePsiThetaPunctured.lean`. It proves2000≤x¹⁄³≤12000 on1e10≤x≤12000³ and therefore excludes the floor1422 cell. The complete first-block gain versus the matched .81 child route is .01·x¹⁄⁶; every seventh-root and lower-scale theta term is retained. The actual theta/Table1 consumers additionally require the explicitly named literature-backed psi/Table1 inputs. They do not use the false all-real1.95 theta predicate or the unproved integer-theta repair. The parent's complete mathematical source-closure replay covers these integration modules separately.

All generated files here are small. Keep original source archives, accepted proof evidence and concise receipts. No large prime lists, datasets or temporary arrays need to be retained.
