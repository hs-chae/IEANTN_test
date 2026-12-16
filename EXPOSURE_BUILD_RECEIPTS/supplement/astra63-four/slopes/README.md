# Exact first-correction rays for Ramanujan

See the [proof and endpoint convention](../REPORT.html#slopes). Keep the sibling checks and envelope directories. First replay the prior calculations. Then run the following commands from this directory.

~~~bash
OMP_NUM_THREADS=12 bash reproduce.sh
OMP_NUM_THREADS=8 bash negative.sh
~~~

The first command reconstructs a complete prime-counting grid through 46,385,646,796,800, compares all 1,440 file hashes, scans with integer upper and lower enclosures, and verifies the fine interval results and table in all three Python optimization modes. Allow tens of minutes on a typical multicore CPU. To replay from an existing grid use the optional arguments --grid /absolute/path/to/grid. The script checks its digests without changing the input directory. It deletes only its temporary files. For segmented regeneration compile grid.cpp using the command in reproduce.sh and call the resulting executable with lower and exclusive upper page numbers and a destination directory. Start and end each segment at multiples of 128. The final grid requires pages 0 through 184319 inclusive.

The second command reproduces a failed pilot extrapolation. short-scan.json describes the provisional results from only the first 2,048 pages. That interval does not reach the analytic overlap. The script finds the specific later counterexample in the full table and checks which of the thirteen displayed coefficients changed. The accepted output is result.json. Its cut keys are in hundredths. The mass recorded in the file excludes the initial contribution described in the proof. The format of records.txt is the same as in envelope, with the actual next prime as the fourth column.

These results use ordinary computational mathematics. There is no new formal proof or source-first verification claim.
