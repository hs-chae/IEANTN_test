# Which original machine observations certify a prime?

**Published snapshot reviewed:** 8adc086d26a34d4650e63a2936c1e81923b500d7.
**Auditor:** independent Codex trace_review. Evidence is Lean kernel proof in the pinned
DeepMind operational/effect model. This experiment measures mathematical observability.

* Two admitted Linux callers differing only in DIT both carry the same 15,244 required
  candidate/divisor pairs through their unique first returns. Their original CT observations
  differ at the second event: DIT on exposes the next fetch, PC 0x400004; DIT off first
  exposes the non-DIT register inputs [0,3273]. Thus the mathematical certificate survives
  a real distinction the original observer makes. On authenticated paths its equivalence
  relation is exactly equality of event lists. See CallerViews.lean.
* Under an observer retaining every PC and every load/store direction, address and byte count,
  two 13-instruction first returns look identical. Both execute the genuine mapped image
  starting at its trial site, with numerator 5 or 7 and divisor 2. Their chronological
  records are respectively [(5,2,false)] and [(7,2,false)]. Only the former supplies the
  sparse certificate for 5. No function of this observation and the queried candidate
  can recover sparse acceptance over all authenticated first returns. This pair starts
  inside the routine; the theorem about fully admitted callers above uses its actual entry.
  See ObserverChoice.lean.
* The sparse checking problem has an exact optimum. Any collection of negative trial pairs
  that makes the verifier accept all 454 candidates must contain all 15,244 distinct
  pairs in the canonical receipt. That collection suffices by itself. The original machine
  supplies every pair on one first return, and the mathematical consumer checks every
  word read back from its 454 slots using this compressed collection. This gives IEANTN
  an ordinary finite certificate with an explicit authentication condition, and separates
  its payload size from the length of the complete execution. The minimum is specific
  to this verifier and representation. See Portable.lean.
* The model's original logical syscall observer returns the empty list on every authenticated
  execution segment. This includes every admitted first return. See Syscalls.lean.

The full-entry fixed workload has the same 454 numerical answers for all admitted callers.
A negative observability statement on general authenticated starts cannot be transplanted
to that restricted family. In particular a constant lookup table can predict known answers
there. The chronological certificate instead ties each tagged pair to a reached division
and its observed branch successor. Its soundness covers arbitrary registers on authenticated
paths. The universal scan lacks any hardware trace acquisition or hardware timing theorem.
The historical divisor-sum application still assumes Dusart 2018 Proposition 5.4.

The prior eight trace modules and their ancestry audit were rebuilt from source in a fresh
object directory. The audit reproduced ancestry.txt byte-for-byte and leanchecker replayed
all nine modules, exit 0. The value paths distinguish the uniform scanner proof from the
separate fixed-program occurrence proof. All nine mandatory project gates remain open;
the published project ledger credits 33/1170 at the reviewed snapshot.
