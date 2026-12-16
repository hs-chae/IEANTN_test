# Earliest starts through 241,580 witnesses

These are supplementary checks developed outside the study arms. See the proof in [the offline report](../REPORT.html). They do not enter any research or review packet for the four conditions.

## Run from a clean checkout

Use Linux x86-64, Python 3.11, Bash, GNU coreutils and findutils, GCC 11.4 with C++17, and the Boost 1.74 development headers. The Linux packages for the C++ step on Ubuntu 22.04 are g++ and libboost-dev. This computation is deterministic and needs no network, seed or input datasets. Start one directory above this one and run

```sh
bash checks/reproduce.sh lcm
bash frontier/reproduce.sh
JOBS=6 bash large/reproduce.sh --csv > earliest.csv
```

The command writes a header and 241,438 rows for ranks 143 through 241,580. For every row the start is minimal for any positive scaled coefficient. The indicated strict upper endpoint is excluded. The last field gives the exhausted index attaining it. The preceding ranks follow from frontier/check.py and its CSV mode. Omit --csv to verify without writing the table. Optional JOBS controls concurrent subprocesses from 1 through 16. Use a private writable TMPDIR with a few GiB available. The script uses a unique temporary directory and removes only that directory on exit. Allow several minutes. Each pass includes CPU-intensive enumeration at 625.

## Contents and trust

* directed.h encloses logarithms with integers. exact.cpp exhausts prime powers using one-sided pruning and Boost exact final comparisons. The five smallest supporting rows come from frontier.
* join.cpp counts distinct witnesses across lists. trials.txt contains proposed intervals and search settings. Each row gives left, right, scaled log threshold in thousandths, partition offset, weight factor, budget multiplier, budget offset, list limit and depth. Selection heuristics can affect reproducibility of the chosen lists across toolchains. Only the integer comparisons certify the results. Each list is regenerated on every replay.
* build.py checks every rank, start, interval, upper obstruction and lower certificate. realtail.py supplies the remaining finite bridge. The published analytic estimate in the report completes the infinite tail.
* result.json commits to the exact enumeration outputs, lower counts, endpoint formula, selected values and hash of the optional CSV body. realtail.json records the last bridge. Replay compares the receipts in three Python optimization modes. The supplementary review record contains private packet and verdict digests for two independent model assessments.

This is a written proof with ordinary computational evidence. Its trust includes the mathematical inputs, algorithms and implementations, compiler, library and operating system correctness, and hardware. It has no Lean or source-first program verification claim.
