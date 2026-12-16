# Sharp first plateaus through rank 10,954,131

Use the [proof in the report](../REPORT.html#peaks). Run after the smaller-rank computations. Keep the sibling million directory, in particular its directed.h and result.json. The analytic prime inputs and multiplier construction are common with the earlier stages. This is a supplementary ordinary computational proof. There is no Lean or source-first program verification claim.

~~~bash
OMP_NUM_THREADS=12 bash reproduce.sh
OMP_NUM_THREADS=12 bash reproduce.sh 5000000
~~~

The first command exhausts the six anchors in increasing order, proves the rank inequalities, verifies 91 consecutive finite lists, rechecks the 1,710-block multiplier calculation, and compares the exact outputs in three Python optimization modes. The second command additionally selects a particular rank during enumeration and prints its exact scaled score at every eligible anchor from 743 onward. The first printed line identifies the earliest anchor and excluded upper endpoint for the constant numerator there. A query does not replace the complete proof replay. Ranks from 1,593,331 to 10,954,131 are supported. Both commands use disposable scratch space. Ten or more GiB of available RAM is useful for running several lists in parallel. Reduce OMP_NUM_THREADS if necessary.

The dictionary in result.json contains the anchor counts, visits, number of exact border checks, rational example values, per-block thresholds and supporting counts. Each block commits to the histogram output by SHA-256. Compiler and library choices can change floating-point proposal ordering. Such a change can prevent digest replication even though every acceptance comparison uses integer or rational arithmetic. Use the recorded build environment. No random seed is used.

Exploratory attempts included overlapping alternatives, a stronger insufficient multiplier criterion and slower enumerations. None is needed for the proof. Only disjoint approved lists are replayed. The 17,461,142 count at 769 is a finite result, with no corresponding first-ray assertion here.
