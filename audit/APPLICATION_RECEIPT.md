# Application verification

The public import is ISAIndependent.Application. The application proof is independent of the previous application formalization. All commands below run from the application checkout using the pinned Lean 4.34.0-rc2.

```sh
sha256sum input/primecover.elf
readelf -alW input/primecover.elf
python3 scripts/inspect_elf.py
python3 scripts/build_fixture.py
python3 scripts/build_steps.py
python3 scripts/build_certificate.py
lake build ISAIndependent.Application
lake env lean audit/ApplicationAxioms.lean
lake env leanchecker -v ISAIndependent.Application
```

The certificate has 454 ordered rows. The largest candidate descent is 43, below the checked budget 64. A trial guard permits at most 310 divisors. Bounds are applied to partial functions whose failure gives no proof. Lean derives the terminating state by replaying successful rows and induction over actual machine steps. The checked step validates each instruction fetch and each 8-byte store. The calculation takes roughly 55 seconds for the certificate alone on the dispatch machine. The assembly generator and the trial-division fixture are untrusted proof inputs.

The root theorem machine_returns uses only the standard propext, Classical.choice and Quot.sound axioms. checked_rows uses only propext. The machine register, flag, memory byte and flat-mapping representation is the fresh engine's explicitly modeled normal execution scope. Auditors are the Lean kernel and the separate leanchecker executable as designated by its receipt. Only one human-independent analytic reconstruction was performed in this application lane.

The standalone replay `lake env leanchecker -v ISAIndependent.Application` completed successfully and included ISAIndependent.Application.Certificate and ISAIndependent.Application.Return. The post-freeze module ISAIndependent.Application.Additional proves canonicalEntry_ok and every_successful_return. The latter recovers the identical returned state from every successful checked fuel bound and proves all 454 checked readbacks. The 82 post-freeze single-step diagnostic records are in diagnostic/steps.tsv.
