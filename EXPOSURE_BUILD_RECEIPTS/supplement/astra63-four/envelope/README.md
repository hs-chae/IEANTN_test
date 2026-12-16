# The exact nondecreasing Ramanujan envelope

Read the [proof and endpoint rule](../REPORT.html#suffix). Run the checks directory's ray verification first for the analytic join and finite bridge. Then use the following command here.

~~~bash
OMP_NUM_THREADS=12 bash reproduce.sh
~~~

The integer sieve constructs all candidate rows without reading any proposed prime counts. The two final count comparisons are cross-checks. An earlier test accidentally checked the exclusive count against an inclusive query and failed. The corrected test and the accepted runs include the prime in that comparison. Integer interval refinement writes the precise table and distribution data. Reproduction requires exact equality with records.txt and result.json, under ordinary, -O and -OO execution.

Each table row gives a record prime, the count there, the shifted count, the next prime capped at the end of the scan, and the list of primes whose shifted jumps lie in that interval. There is no header. For the mass dictionary, key 0 denotes the full interval starting at the global minimum. Keys 1 to 10 start at level zero and end at the corresponding multiple of one tenth. Threshold keys are in thousandths. The final row ends at 331318235738 after the last relevant jump.

The first pair of assessments reviewed the envelope with the continuation stated as a dependency. One requested its proof. The linked second packet supplied the analytic argument and finite computation. Both new reviewers checked it. This is written mathematics with conventional numerical inputs, not a Lean proof or source-first program verification.
