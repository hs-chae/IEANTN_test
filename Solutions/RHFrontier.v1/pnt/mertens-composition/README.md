# Actual finite-theta to reciprocal-prime Mertens composition

This is a separate two-Lean-source addendum to the completed 2,443-module registered graph. It changes no canonical statement, metadata edge, Lake root, numerical input or original experimental outcome.

`FiniteMertensActual.from_published_psi_table` explicitly applies `FiniteThetaSafe.v1.challenge_bounds` to the published `Buthe.v1.theorem_2_psi` and complete `table_1_interval_bounds`, and then passes the resulting theta theorem to `RHReciprocalMertens.v1.challenge_finite_bound`. `actual_reciprocal_sum` applies the instantiated node to the actual sum of reciprocal primes, for every real `10^10 <= x <= 10^19`.

Remaining assumptions are RH, the literal BFKNW Proposition15 source contract, the existing BFKNW zero-mass input, and the published psi/Table1 inputs. This composition does not prove those literature inputs. It does not use the false all-real theta bound, the unproved integer-theta restriction, or Lee–Nosal's theta bound. Its finite radius is exactly the existing `IEANTN.ReciprocalMertens.finiteCurve`; no additional optimization or numerical claim is introduced.

The audit checks both types and proof values, two direct canonical theorem applications, ten transitive provider edges, all five source proof arguments in both roots, standard axioms only, and the explicit false-theta/integer/LN/native/admit exclusions. This is kernel mathematics, not a new source-first program-verification result.

## Reproduce from a clean environment

Use the repository's pinned Lean4.34.0-rc2, Mathlib71a80585 and eight generic dependencies. Linux Python3.10+ and `/usr/bin/time` are required.

First complete the **guarded generation and complete replay steps** in [the public full2443 reproduction README](../../pv/final/v2/README.md), including its required population-source input and its separately checked RAM/disk policy. That procedure must finish with the full2443 `RESULT.json`; a scoped or preflight receipt is insufficient. Preserve the actual generic-context path and completed full-run output path from that procedure. No predecessor application-object cache is permitted.

Then, inside a64GiB bounded run using the same resource adapter, compile just this addendum with those existing outputs. **From the checkout root**, run the following addendum command; the first two paths refer to the context and completed full-run outputs just produced:

```sh
python3 Solutions/RHFrontier.v1/pnt/mertens-composition/reproduce.py --context /absolute/owned/context.json --full-run /absolute/owned/full2443 --out /absolute/owned/mertens-composition
```

The addendum verifies the completed full manifest, compiler, generic pins, and exact356-module transitive source/object associations before using that bank, then compiles both new sources into a fresh output. `--preflight-only` checks inputs but explicitly provides no proof acceptance. Use fresh output directories for every repeat.

The helper also recognizes the exact original completed current-study2443 receipt and its frozen356-object association, permitting reproduction against that accepted bank without rebuilding it. It accepts no other historical or predecessor cache. Fresh producers are checked against the final run's successful per-module receipts. For a resumed replay, checkpoint producers are resolved through `PREFIX_ACCEPTANCE.json`: the original receipt path and hash, saved compiler row, original and final object bytes, source snapshot, recursive imports, compiler logs and generic context are checked. Keep those original checkpoint receipts and logs available. Relocatable compiler-context object hashes may differ from the original current-study hashes.

For Python optimization controls, repeat the final command with `python3 -O` and `python3 -OO`, always with fresh output directories. `test_cli.py` additionally checks preflight and rejection behavior in all three modes. All source/parameter/receipt hashes are in `SOURCE_LOCK.json` and the package's source manifest. Compiler/runtime, OS and hardware correctness remain the ordinary pinned Lean infrastructure trust boundary. Successful kernel builds do not imply completion of the separate source audit.

The checkpoint lookup correction has passed the actual original completed-bank route in all three Python modes (six source compilations and fifteen CLI controls), and twenty-seven fresh/modular schema-adapter routes using356 real producer records and objects. Fifty-two unchanged producer sources were genuinely recompiled because their historical records used combined output logs; separate streams were not invented. These adapter tests are not another complete2443 replay. The preserved old helper reproduced the precise missing-checkpoint-receipt failure in all three modes. See `evidence/PREFIX_REPLAY_FIX.json`.
