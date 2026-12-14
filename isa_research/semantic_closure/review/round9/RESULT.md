# Prime cover optimization at deed0ba4

The original authenticated program returns 454 primes. The fixed sparse checker needs exactly
15,244 distinct candidate/divisor pairs for those specific outputs, as certified in round eight.
This independent review concerns all finite pools of primes for the same strict interval problem.

A different explicit pool contains 454 primes and needs 15,213 distinct trial pairs, saving
31. It covers every real x from 3273 inclusive to 89693 exclusive by a prime strictly between
x and x+x/125. WeightedCover.lean checks the actual primes, real-interval coverage, counts and
distinctness. This pool comes from a separate arithmetic computation and is not the machine's
returned buffer. Auditor: independent Codex trace_review; pinned Lean 4.34.0-rc2.

weighted.py computes the candidate via both a forward minimum-weight path and a backward
greedy pass. The backward pass chooses the least prime strictly above 125/126 of the following
boundary, starting with the sentinel 90410. The forward path and backward pass agree on the
454-prime, 15,213-pair cost. Proof of the unrestricted lower bound is in progress. The
published ledger still credits 33/1170, with all nine mandatory gates open.
