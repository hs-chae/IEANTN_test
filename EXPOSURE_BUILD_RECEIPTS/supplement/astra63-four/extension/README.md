# Exact rank limits from 241,581 through 1,593,330

The offline [report](../REPORT.html#larger) gives the formulas, hypotheses and proof for both tables. The result is unconditional written mathematics using ordinary computational evidence. These programs do not establish Lean or source-first PV. Trust the compiler, arithmetic library, interpreter, OS, processor and the cited analytic theorems. Floating-point calculations in the lower searches propose lists only. Every gain test is directed and integral. Retain the pinned toolchain for byte-identical proposed lists.

Start in the study directory with a clean Ubuntu 22.04 x86-64 installation, GNU coreutils and findutils, Bash, g++ 11.4.0, libboost-dev 1.74 and Python 3.11.14. Python 3.10.12 was also used for independent reconstruction. No third-party Python packages, random seeds or online services are used. Allow several GiB of space and memory. In the commands below the level of parallelism affects runtime. Change JOBS to any integer from 1 through 16. A four-core run may take tens of minutes.

~~~bash
set -eu
bash checks/reproduce.sh lcm
bash frontier/reproduce.sh
JOBS=4 bash large/reproduce.sh --csv > first.csv
python3 -IB extension/log_bound.py
JOBS=4 bash extension/reproduce.sh --csv > middle.csv
JOBS=4 bash million/reproduce.sh --csv > last.csv
for f in first.csv middle.csv last.csv
do
  tail -n +2 "$f" | sha256sum
done
~~~

For each step, reproduce.sh builds the actual programs in a fresh temporary directory, runs the exhaustive enumerations and the lower witness counts using trials.txt, reconstructs the entire coefficient table and the multiplier bridge, and compares with result.json and tail.json. The Python acceptance tests run in default, -O and -OO modes. Each CSV is checked before release. No precomputed search outputs are needed. The checks consume earlier results, so run the commands in order. The scripts clean only their own temporary builds and intermediate lists. The optional CSV exports can be regenerated.

For each rank r, q631, q729, q733 and q739 are the exact rational scaled scores at the indicated index. An empty field denotes that the index has too few positive scores. Read the onset and coefficient rules in the [first extension](../REPORT.html#larger) and [second extension](../REPORT.html#million). Body hashes exclude the header and include the final LF. Verification receipts list both independent reconstructions and the local replay resources. The allocation and discovery dataset is separate.

## Corrections and failed attempts

The earlier written product bound in the logarithm argument was false. Its tighter replacement is derived in the report and checked by log_bound.py. No numerical source change was needed. The first million-rank CSV test rejected an empty export because a row write was missing, while the internal table digest was already computed. The corrected build and both independent reconstructions gave the same body hash. One reviewer compared the raw table without a header. The earlier two assessment launches for that table failed at the provider usage limit. Those attempts have no verdicts.

The original fixed proposal for the first tail failed near 19,632. The script shortens failing intervals. The stronger multiplier test for the second table missed at 17,161, which the final list method covers directly. No failed test is used as a proof of mathematical impossibility.
