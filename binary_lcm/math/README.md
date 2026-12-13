# Mathematical consumer and source characterization

The historical release is committed in
`Solutions/LCMSourcePV.v1/capsules/PRIMECOVER_SOURCE_FIRST_V5.zip` at baseline
`9f108629f0039584250b5e5d781f5313bb3d0ea8`. All paths below inside the capsule
start with `primecover/source-only-v2/`.

- `EXPECTED_OUTPUTS.json`, row (3273, 89693, 125, 512), gives the historical 454
  ordered output words. `BinaryLCM/ReferenceData.lean` contains exactly those
  natural numbers. The build compares the vectors element by element.
- `lean/LCMSourcePV/PrimeCover/Certified3273D125.lean` gives a proper divisor
  for every skipped candidate between each emitted prime and the admissible upper
  endpoint. The build extracts those factors as data. The archived
  `factorTraceCheck` and its proved soundness theorem check the ranges and
  factors in Lean. `BinaryLCM.reference_checked` checks the primes by trial
  division to the square root, both strict edge inequalities, and the final
  tail condition. `BinaryLCM.greedy_output` identifies the full list in
  order with the original bounded greedy computation. `BinaryLCM.source_output`
  specializes the archived source-body semantics to the very same list.
- The four modules `lean/E1Tertiary/{LcmBase,LcmConstant,LcmTail,LcmSurplus}.lean`
  rebuild byte for byte from the capsule. They choose the six primes and prove
  the divisor-sum comparison. The branch specializes the original
  `E1Tertiary.LcmSurplus.quantitative_of_gap` with the real interval cover.
  Its type for the conclusion, including strict inequalities and natural
  witness, is the one in `lean/E1Tertiary/LcmFinal.lean`,
  `E1Tertiary.LcmFinal.quantitative`.
- The only analytic premise on this route is
  `Dusart2018.v1.proposition_5_4`. The source is Pierre Dusart,
  *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018),
  §5.2, Proposition 5.4, p. 242, DOI 10.1007/s11139-016-9839-4.
  For every real x ≥ 89693 it gives a prime in (x, x + x/(log x)³].
  `E1Tertiary.LcmTail.gap` proves the required strict relative bound
  on this ray. The lower range uses the separate finite result.

From the repository root run `lake exe cache get` for the pinned mathlib
dependency, then `python3 binary_lcm/math/build.py`. Set `LCM_PACKAGE_DIR`
to reuse a directory of prebuilt Lake packages at the same revisions. The
script recompiles the scoped IEANTN definitions, source model and consumer,
compares the archived C bytes to the input in `binary_lcm/image/`, prints
the audited types and axioms, and records module wall times in
`binary_lcm/math/.build/timings.json`. The output directory is also an
entry for `LEAN_PATH` for the final ISA integration.
