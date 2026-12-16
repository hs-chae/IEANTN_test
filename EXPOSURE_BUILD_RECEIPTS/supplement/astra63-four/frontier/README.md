# Exact LCM thresholds through rank 142

This independent replay tests the table of L1UNL, second checkpoint. Its two text files contain proposed rational ratios from that submission, stripped of diagnostics. They confer no mathematical premise. Each line gives the inclusive first and last integers followed by proposed values of m/L. All factors, integrality, distinctness and lower bounds are recomputed. No prime cache or search history is required.

From the parent directory on a clean Linux system with Bash, Python 3.11, GNU coreutils and g++ run

```sh
bash checks/reproduce.sh lcm
bash frontier/reproduce.sh
(cd frontier && python3 -IB check.py --csv) > endpoints.csv
```

The first step regenerates the small obstruction rows and the analytic constants for the infinite tail. The second reproduces all seven larger rows by two independent sets of prime choices combined at an exact size threshold. It tests the piecewise formula against the derived lower and upper bounds and compares the receipt. The last optional command expands the formula to all 9,654 rational endpoints. Read each entry as a strict upper limit on the scaled coefficient. For starts through 378 a missing positive rank is impossible. For 379 through 396 only ranks up to ten are included. The last column identifies an exhausted index with the same LCM or a later obstruction. See the study report for the proof and the separate exact one-third thresholds.

Numerical results use ordinary integer computation. The mathematical proofs depend on correct execution of the included code and the cited published analytic input. Neither a Lean proof nor source-first PV is claimed.
