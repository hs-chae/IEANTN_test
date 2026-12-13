# Baseline before machine verification

The `binary` worktree starts at hs-chae/IEANTN_test branch
`research/lcm-source-first-pv-20261112`, commit
`9f108629f0039584250b5e5d781f5313bb3d0ea8` (parent
`bf486e2783a9ce9d91c11066033d60975cf34a8d`). Its
`Solutions/LCMSourcePV.v1/capsules/` directory preserves the producer and the
source-first verification artifacts. The matching unpacked working release was
`ivy/ieantn-lcm-source-pv-20261112`. Lean is 4.34.0-rc2.

The recovered C implements trial division from 2 while d ≤ n/d, a descending
search from floor(((den+1)a−1)/den) strictly above a, and appends each selected
word while count < fuel and a < tail. Search failure returns the partial
count. Fuel 512 bounds both iterations and required output storage. The
historical driver calls pc_cover(3273,89693,125,512,out) and writes one
little-endian uint64 count followed by that many uint64 values on its recorded
platform. The archived record has 454 values. The existing verification is
source-level. This baseline contains no theorem of instruction execution for
this output.

The target is the original E1Tertiary.LcmFinal.quantitative. It assumes
Dusart2018.v1.proposition_5_4 and quantifies over n ≥ 10712529. Its actual
conclusion asks for a natural m strictly below the initial-segment LCM with
strict σ surplus (1+1/(10n)); positivity is implicit. The finite subgoal is
for real x in [3273,89693), with both interval comparisons strict.
