# Four-arm Astra study of Strong LCM and Strong Ramanujan

The preregistered design is in [PROTOCOL.md](PROTOCOL.md). The experiment starts at [the frozen commit](https://github.com/hs-chae/IEANTN_test/tree/1e256b061121295d2136380efd74a5b097329318). Its parent is the validated scientific baseline. No new result here changes the theorem graph. Computations in checks/ are independent after-the-fact verification, excluded from scores. The exploratory study and its incomplete attempts remain separate.

## Supplementary computations

Read the [offline mathematical report](REPORT.html). It gives the proofs for the finite and infinite ranges, the distinction between strict roots and jump endpoints, and the status of the four-arm comparison. The [initial rank extension](frontier/README.md) and the [higher-rank extension](large/README.md) are separate from the four discovery conditions. Follow their reproduction instructions after the LCM check below. The higher-rank step requires the Boost 1.74 development headers. The [two further rank tables](extension/README.md) extend the sharp earliest-start calculation through rank 1,593,330. They include the corrected logarithm argument, strict interpolation rules and replay instructions.

## Reproduce the independent mathematical checks

On Linux x86-64 with a little-endian ABI, use Python 3.11, GNU C++ 11.4 with OpenMP, GNU coreutils, libc, libstdc++ and libubsan. The recorded interpreter was 3.11.14. No Python packages, network, external datasets, credentials, Lean or numerical libraries are needed for this step. Run from this directory.

~~~bash
bash checks/reproduce.sh lcm
bash checks/reproduce.sh local
OMP_NUM_THREADS=14 bash checks/reproduce.sh ray
~~~

The first command regenerates exhaustive obstructions, small proposals, ranked exact table, bridge and large-argument arithmetic. The second tests the local Ramanujan crossing, directed decimal conversions and analytic tail arithmetic. The third also regenerates all prime-count bins through 30,198,988,800,000, matches 938 files by SHA-256, checks the continuous interval cover, then evaluates the critical cells with a second counting method. The single all argument runs the first and third commands. The large replay requires a writable temporary filesystem with about 1 GiB free and at least 2 GiB of working memory. Set TMPDIR for a private scratch filesystem. The script removes only its own temporary tree. CPU time varies considerably. The last successful line for the chosen mode says Independent checks passed.

The finite bridge uses exact integer enclosures. Correctness rests on the written arguments, cited theorems and the ordinary execution environment including the compiler, interpreter, libraries, OS, CPU, memory and storage. These checks are neither kernel proofs nor source-first PV. No inference about the authors' underlying numerical computations follows from matching our output hashes. The supplied proposal list is reproducible. Its generator has no authority over acceptance, which comes from checked divisor ratios plus a separate exhaustive upper obstruction.

## Reproduce the academic relay

Only the isolated relay has external academic access. The CLI below is for the orchestrator. It creates a fresh per-query run with no prior query context or research mounts. Researchers must never be given this process or a general shell outside their own offline compute environment.

Use Linux x86-64 with working unprivileged user and network namespaces, unshare, curl, CA certificates and a clean standalone CPython 3.11.14 base installation with a separate virtual environment. The base Python directory is mounted read-only inside the relay, so it must contain the interpreter and standard library only. The pinned bubblewrap binary is distributed in the Linux x64 package of Codex CLI 0.177.4. Its expected SHA-256 is checked before use. Do not weaken host protections if namespaces are unavailable. Use a machine with the required isolation support.

~~~bash
uv venv --python 3.11.14 .venv
uv pip install --python .venv/bin/python -r academic-requirements.txt
npm install --prefix .relay-dist --ignore-scripts @openai/codex@0.177.4
BWRAP="$(find .relay-dist -type f -path '*/x86_64-unknown-linux-musl/codex-resources/bwrap' -print -quit)"
.venv/bin/python -IB academic.py --setup --bwrap "$BWRAP"
.venv/bin/python -IB academic.py 'semantic: Are there primes between consecutive powers?'
.venv/bin/python -IB academic.py 'theorem: π(x) error bound prime number theorem RH'
.venv/bin/python -IB academic.py 'keywords: highly abundant numbers'
.venv/bin/python -IB academic.py 'abstract: 2403.11814'
.venv/bin/python -IB academic.py 'references: W1512503533'
.venv/bin/python -IB academic.py 'citations: W1512503533'
.venv/bin/python -IB academic.py 'related: W1512503533'
.venv/bin/python -IB academic.py 'paper: 2009.13791v1'
~~~

The search layer queries [OpenAlex](https://help.openalex.org/data/works/), [Crossref](https://www.crossref.org/documentation/retrieve-metadata/rest-api/) and [arXiv](https://info.arxiv.org/help/api/index.html). It expands selected mathematical symbols, retrieves academic records and ranks their title and abstract text using the frozen [MiniLM model](https://huggingface.co/Xenova/all-MiniLM-L6-v2/tree/751bff37182d3f1213fa05d7196b954e230abad9) plus term overlap. Related and citation requests use indexed edges. Multiple records with the same normalized title can represent different versions. Confirm the exact PDF and theorem before mathematical use. Metadata, including abstracts, is bibliographic evidence only. The search is open-ended but coverage, access rights, rate limits, translations and rankings depend on the live indexes.

Successful calls produce runs/ with private event logs, a digest-bound response and, for deliveries, a PDF and extracted text. A rejected general URL exits 2. An unavailable or ambiguous item exits 3 and records a private bibliographic exception for identity and acquisition review. The standalone CLI starts from an empty local catalogue. The actual experiment preloads the same [35 papers](../astra63-rh/catalogue.json) for all researchers. An exception in the study can be resolved only as a documented acquisition failure, verified metadata, or a genuine publication with version and digest. No mathematical advice goes back through this channel.

## Limits of replication

The research population, inputs and tool versions are pinned by manifest.json. Provider-side sampling seeds and backend weights were unavailable. Numerical artifacts can be regenerated exactly. Independent model runs and changing scholarly search indexes cannot be expected to reproduce identical discoveries. Private query histories, user context, credentials and model transcripts are excluded from publication.

