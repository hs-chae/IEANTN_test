#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${ISA_BASE_REPLAY:?Set to the previous independent ISA replay directory}"
: "${ASL_PREDECESSOR:?Set to the prior ASL language replay directory}"
: "${ASL_LEGACY:?Set to the historical ASLi source checkout}"
: "${ASL_HERD:?Set to the herdtools7 source checkout}"
: "${ARM_XML_ARCHIVE:?Set to the December 2019 Arm archive}"
: "${ISA_CLOSURE_OUT:?Select a new directory for this run}"
out=$(realpath -m "$ISA_CLOSURE_OUT")
mkdir "$out"
export ASL_OUT="$out" ASL_MATH_ENV="$ISA_BASE_REPLAY/transfer-env"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
python3 dependencies.py "$ARM_XML_ARCHIVE"
export ASL_SYSREG="${ASL_SYSREG:-${ARM_SYSREG_ARCHIVE:?Set the pinned 2019 SysReg archive}}"
python3 legacy_round_source.py "$ASL_LEGACY"
sysreg_args=()
if [[ -n ${ARM_SYSREG_ARCHIVE:-} ]]; then sysreg_args=(--sysregs "$ARM_SYSREG_ARCHIVE"); fi
python3 fp/source.py "$ARM_XML_ARCHIVE" "${sysreg_args[@]}"
bash asl/verify.sh > "$out/asl.log" 2>&1 || { tail -40 "$out/asl.log"; exit 1; }
ASL_OUT="$out/early-return" ASL_SNAPSHOT="$out" ASL_ARCHIVE="$ARM_XML_ARCHIVE" \
  bash asl/early_return/verify.sh > "$out/early-return.log" 2>&1 ||
  { tail -30 "$out/early-return.log"; exit 1; }
source "$ASL_MATH_ENV"
export LEAN_PATH="$out:$ISA_BASE_REPLAY/transfer:$ISA_BASE_REPLAY/consumer:$ISA_BASE_REPLAY/fresh/.lake/build/lib/lean:$ISA_BASE_REPLAY/fp/.lake/build/lib/lean:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
modules=()
compile() {
  local src=$1 module=$2 object_root=${3:-$out}
  local file=${module//./\/}
  mkdir -p "$object_root/$(dirname "$file")"
  (cd "$src" && lean -s 65536 -o "$object_root/$file.olean" "$file.lean") > "$out/$module.log" 2>&1 ||
    { tail -40 "$out/$module.log"; exit 1; }
  modules+=("$module")
}
leanchecker -v AslClosure.StagePages AslClosure.PageReturn AslClosure.StagePort
for m in Store DecodeStore IndependentStore RawStore StateRelation Permissions RawStep Reference Endpoint Audit; do compile . "LCMClosure.$m"; done
for m in Logical BitMask Periodic FFTMask ValueAudit; do compile . "OriginalClosure.$m"; done
compile . LCMClosure.StructuralAudit
python3 controls.py "$out/controls"
leanchecker -v "${modules[@]}" AslClosure.Source AslClosure.DDIInputs AslClosure.Operators AslClosure.Published AslClosure.Interpreter AslClosure.CallDispatch AslClosure.HelperLibrary AslClosure.Procedures AslClosure.HelperControls AslClosure.Machine AslClosure.Audit
printf '%s\n' "${modules[@]}" > "$out/rebuilt-modules.txt"
: "${LCM_PACKAGE_DIR:?Set to the pinned root Lake packages directory}"
python3 fp/replay.py --packages "$LCM_PACKAGE_DIR" \
  --archive "$ARM_XML_ARCHIVE" "${sysreg_args[@]}" --negative --out "$out/fp" > "$out/fp.log" 2>&1 || { tail -35 "$out/fp.log"; exit 1; }
python3 hol_bridge/replay.py --out "$out/original-kernels" \
  --dm "${ISA_DM_ROOT:?Set to the pinned DeepMind repository}" \
  --sb "${ISA_SB_ROOT:?Set to the pinned original s2n repository}" \
  --hol "${ISA_HOL_ROOT:?Set to the built pinned HOL Light repository}" > "$out/original-kernels.log" 2>&1 || { tail -35 "$out/original-kernels.log"; exit 1; }

# Include the freshly rebuilt original hint semantics when checking the inverse
# raw-word coverage and complete native Lean successor law.
export LEAN_PATH="$out/original-kernels/lean:$LEAN_PATH"
for m in NativeStore NativeEndpoint Issued WriteHistory WriteAudit StoredCover; do compile . "LCMClosure.$m"; done
leanchecker -v LCMClosure.NativeStore LCMClosure.NativeEndpoint LCMClosure.Issued LCMClosure.WriteHistory LCMClosure.WriteAudit LCMClosure.StoredCover
compile . OriginalClosure.OriginalRows
compile . OriginalClosure.Return
compile . OriginalClosure.MemoryRow
for m in DivisionAudit ShiftAudit ConditionalAudit SelectAudit TestBranchAudit MultiplyAudit MultiplyOutside MultiplyPartition MultiplyParentAudit BranchLookahead; do compile . "OriginalClosure.$m"; done
leanchecker -v OriginalClosure.DivisionAudit OriginalClosure.ShiftAudit OriginalClosure.ConditionalAudit OriginalClosure.SelectAudit OriginalClosure.TestBranchAudit OriginalClosure.MultiplyAudit OriginalClosure.MultiplyOutside OriginalClosure.MultiplyPartition OriginalClosure.MultiplyParentAudit OriginalClosure.BranchLookahead
compile . OriginalClosure.BranchFamilies
compile . OriginalClosure.BranchFamiliesAudit
leanchecker -v OriginalClosure.BranchFamilies OriginalClosure.BranchFamiliesAudit
diff -u evidence/branch-families-lean.txt "$out/OriginalClosure.BranchFamiliesAudit.log"
compile . OriginalClosure.BranchAudit
compile . LCMClosure.ThreeStores
compile . OriginalClosure.ImmediateMemoryAudit
for m in StructureOutsideAudit StructureOneAudit StructureManyAudit InterleavedAudit StructurePartitionAudit; do compile . "OriginalClosure.$m"; done
leanchecker -v OriginalClosure.StructureOutsideAudit OriginalClosure.StructureOneAudit OriginalClosure.StructureManyAudit OriginalClosure.InterleavedAudit OriginalClosure.StructurePartitionAudit
python3 -c 'import sys,structure_outside_rows,structure_one_rows,structure_many_rows,interleaved_rows,structure_partition_rows; from pathlib import Path; out=Path(sys.argv[1]); structure_outside_rows.replayed(out); structure_one_rows.replayed(out); structure_many_rows.replayed(out); interleaved_rows.replayed(out); structure_partition_rows.replayed(out)' "$out"
compile . OriginalClosure.AddressingAudit
leanchecker -v OriginalClosure.AddressingAudit
python3 -c 'import sys; from pathlib import Path; import addressing_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
compile . OriginalClosure.RegisterGridAudit
leanchecker -v OriginalClosure.RegisterGridAudit
python3 -c 'import sys; from pathlib import Path; import register_grid_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
compile . OriginalClosure.UnscaledAudit
leanchecker -v OriginalClosure.UnscaledAudit
python3 -c 'import sys; from pathlib import Path; import unscaled_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
compile . OriginalClosure.NarrowWritebackAudit
leanchecker -v OriginalClosure.NarrowWritebackAudit
python3 -c 'import sys; from pathlib import Path; import narrow_writeback_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
compile . OriginalClosure.WritebackAudit
leanchecker -v OriginalClosure.WritebackAudit
python3 -c 'import sys; from pathlib import Path; import writeback_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
compile . OriginalClosure.LiteralMemoryAudit
leanchecker -v OriginalClosure.LiteralMemoryAudit
python3 -c 'import sys; from pathlib import Path; import literal_memory_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
compile . OriginalClosure.PrefetchAudit
leanchecker -v OriginalClosure.PrefetchAudit
python3 -c 'import sys; from pathlib import Path; import prefetch_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
compile . OriginalClosure.ImmediatePartitionAudit
leanchecker -v OriginalClosure.ImmediatePartitionAudit
python3 -c 'import sys; from pathlib import Path; import memory_partition_rows as m; m.replayed(Path(sys.argv[1]))' "$out"
for m in PhysicalStoreSite PhysicalStoreConsumer PhysicalStoreAudit; do compile . "LCMClosure.$m"; done
leanchecker -v OriginalClosure.ImmediateMemoryAudit LCMClosure.PhysicalStoreSite LCMClosure.PhysicalStoreConsumer LCMClosure.PhysicalStoreAudit
diff -u evidence/immediate-memory-lean.txt "$out/OriginalClosure.ImmediateMemoryAudit.log"
diff -u evidence/physical-store-lean.txt "$out/LCMClosure.PhysicalStoreAudit.log"
compile . LCMClosure.StoreLog
compile . LCMClosure.LogAudit
for m in RoundingInput LegacyRounding RoundingControls UnsignedDivision DivisionDecoder DivisionMachine DivisionConsumer PrimeTrial DivisionTrace DivisionCover DivisionAudit; do compile . "LCMClosure.$m"; done
leanchecker -v LCMClosure.RoundingControls LCMClosure.LegacyRounding LCMClosure.UnsignedDivision LCMClosure.DivisionDecoder LCMClosure.DivisionMachine LCMClosure.DivisionConsumer LCMClosure.PrimeTrial LCMClosure.DivisionTrace LCMClosure.DivisionCover LCMClosure.DivisionAudit
for m in TrialCertificate TrialRun TrialReach UniqueTrace EventTrials GapCertificate TrialChecker Distinct ExtraStep RoundSixAudit; do compile review/round6 "$m"; done
for m in TrialArithmetic TrialSegment TrialWitness TrialCover TrialAudit; do compile . "LCMClosure.$m"; done
leanchecker -v TrialCertificate TrialRun TrialReach UniqueTrace EventTrials GapCertificate TrialChecker Distinct ExtraStep RoundSixAudit LCMClosure.TrialArithmetic LCMClosure.TrialSegment LCMClosure.TrialWitness LCMClosure.TrialCover LCMClosure.TrialAudit
python3 division_physical.py "$out/original-kernels/udiv-formula.cert"
for m in ArchitecturalQuotient CheckedDivision DivisionTokens DivisionTerms PhysicalDivision DivisionHandoff DivisionSitesAudit; do compile . "LCMClosure.$m"; done
leanchecker -v LCMClosure.ArchitecturalQuotient LCMClosure.CheckedDivision LCMClosure.DivisionTokens LCMClosure.DivisionTerms LCMClosure.PhysicalDivision LCMClosure.DivisionHandoff LCMClosure.DivisionSitesAudit
diff -u evidence/physical-division-lean.txt "$out/LCMClosure.DivisionSitesAudit.log"
round_seven=(Grammar Authenticated PhysicalObservation Decoder Transcript Receipt Visible WrongImage RoundSevenAudit)
for m in "${round_seven[@]}"; do compile review/round7 "$m"; done
leanchecker -v "${round_seven[@]}"
diff -u review/round7/ancestry.txt "$out/RoundSevenAudit.log"
round_eight=(CallerViews Syscalls ObserverChoice Portable)
for m in "${round_eight[@]}"; do compile review/round8 "$m"; done
leanchecker -v "${round_eight[@]}"
round_nine=(PrimeWindows WeightedCover WeightedMinimum MinimumCover WeightedHistorical MonotoneCosts MachineComparison WeightedAudit)
for m in "${round_nine[@]}"; do compile review/round9 "$m"; done
leanchecker -v "${round_nine[@]}"
diff -u review/round9/ancestry.txt "$out/WeightedAudit.log"
for m in SourceReturn ReturnControl EveryByte ReturnAudit; do compile review/round10 "$m"; done
leanchecker -v SourceReturn ReturnControl EveryByte ReturnAudit
diff -u review/round10/ancestry.txt "$out/ReturnAudit.log"
for m in Prefilled PhysicalWrites EveryPrefix IssueAudit; do compile review/round11 "$m"; done
leanchecker -v Prefilled PhysicalWrites EveryPrefix IssueAudit
diff -u review/round11/ancestry.txt "$out/IssueAudit.log"
for m in DivisionReceipt DivisionQuadrants PrefilledTrials DivisionAudit; do compile review/round12 "$m"; done
leanchecker -v DivisionReceipt DivisionQuadrants PrefilledTrials DivisionAudit
diff -u review/round12/ancestry.txt "$out/DivisionAudit.log"
leanchecker -v OriginalClosure.OriginalRows OriginalClosure.Return OriginalClosure.MemoryRow OriginalClosure.BranchAudit LCMClosure.ThreeStores LCMClosure.StoreLog LCMClosure.LogAudit
round_fourteen=(Measured Scheduled MeasuredRoute OriginalSchedule Accounting RowPartition TotalLength Mutation Codec Census ExactReturn Lossless GuardReadback Audit14)
for m in "${round_fourteen[@]}"; do compile review/round14 "$m"; done
leanchecker -v "${round_fourteen[@]}"
diff -u review/round14/ancestry.txt "$out/Audit14.log"
for m in GuardMemory GuardMemoryAudit; do compile . "LCMClosure.$m"; done
leanchecker -v LCMClosure.GuardMemory LCMClosure.GuardMemoryAudit
diff -u evidence/guard-memory-lean.txt "$out/LCMClosure.GuardMemoryAudit.log"
g2_modules=(G2Fetch G2Division G2Sites G2Application G2Controls G2Count G2Production G2Audit G2StoreMemory G2StoreSite G2Complete G2StoreControl G2StoreAudit G2MappedAudit)
for m in "${g2_modules[@]}"; do compile review/g2 "$m"; done
leanchecker -v "${g2_modules[@]}"
python3 review/g2/ledger.py
python3 review/g2/source.py "$ARM_XML_ARCHIVE"
fp_objects=("$out"/fp/replay-*/objects)
[[ ${#fp_objects[@]} -eq 1 && -d ${fp_objects[0]} ]]
export LEAN_PATH="${fp_objects[0]}:$ISA_BASE_REPLAY/fp-process:$LEAN_PATH"
python3 fp_implementation_control.py "$out/fp-source-control" --semantic
for m in FFTApplication FFTVisit FFTGuard FFTTerminal FFTFetched FFTNativeSuffix FFTAudit RoundingAudit; do compile . "OriginalClosure.$m"; done
leanchecker -v OriginalClosure.FFTApplication OriginalClosure.FFTVisit OriginalClosure.FFTGuard OriginalClosure.FFTTerminal OriginalClosure.FFTFetched OriginalClosure.FFTNativeSuffix OriginalClosure.FFTAudit OriginalClosure.RoundingAudit
python3 scalar_source.py "$ARM_XML_ARCHIVE" "$out/ScalarXML.lean"
compile "$out" ScalarXML
scalar_modules=(ScalarDecode ScalarPorts ScalarWords ScalarExecute ScalarFetch ScalarTables ScalarSteps ScalarWorkload ScalarApplications ScalarAudit)
for m in "${scalar_modules[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v ScalarXML "${scalar_modules[@]/#/OriginalClosure.}"
diff -u evidence/scalar-execution-lean.txt "$out/OriginalClosure.ScalarAudit.log"
for m in NuImage FftwImage; do compile ../fp "FreshFP.$m" "${fp_objects[0]}"; done
leanchecker -v FreshFP.NuImage FreshFP.FftwImage
python3 fp_control_source.py "$ARM_XML_ARCHIVE" "$out/ControlXML.lean"
compile "$out" ControlXML
control_modules=(FPControlDecode FPControlWords FPCompareEffect FPSelectCondition FPControlOperands FPControlExecute FPControlFetch FPControlApplication FPControlExamples FPControlAudit)
for m in "${control_modules[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v ControlXML "${control_modules[@]/#/OriginalClosure.}"
diff -u evidence/fp-control-lean.txt "$out/OriginalClosure.FPControlAudit.log"
round_thirteen=(RawControl CompleteDecode RawInventory Admission ReturnedControl ControlAudit SharpThreshold)
for m in "${round_thirteen[@]}"; do compile review/round13 "$m"; done
for m in FPRawDispatch FPControlAgreement FPRawAudit; do compile . "OriginalClosure.$m"; done
leanchecker -v "${round_thirteen[@]}" OriginalClosure.FPRawDispatch OriginalClosure.FPControlAgreement OriginalClosure.FPRawAudit
diff -u evidence/fp-control-workload-lean.txt "$out/OriginalClosure.FPRawAudit.log"
compile review/round14 PublicFPBoundary
leanchecker -v PublicFPBoundary
python3 fp_control_mutations.py "$out/ControlXML.lean" "$out/fp-control-mutations"
python3 vector_source.py "$ARM_XML_ARCHIVE" "$out/VectorXML.lean"
compile "$out" VectorXML
vector_modules=(WordTable VectorDecode VectorWords VectorElem VectorExecute VectorFetch VectorTables VectorSteps VectorApplications VectorExamples VectorAgreement VectorInventory VectorAudit)
for m in "${vector_modules[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v VectorXML "${vector_modules[@]/#/OriginalClosure.}"
diff -u evidence/vector-workload-lean.txt "$out/OriginalClosure.VectorAudit.log"
scalar_raw=(ScalarRawWords ScalarRawSteps ScalarRawApplications ScalarRawInventory ScalarRawClosure ScalarRawAudit)
for m in "${scalar_raw[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v "${scalar_raw[@]/#/OriginalClosure.}"
diff -u evidence/scalar-workload-lean.txt "$out/OriginalClosure.ScalarRawAudit.log"
python3 move_source.py "$ARM_XML_ARCHIVE" "$out/MoveXML.lean"
compile "$out" MoveXML
dup_modules=(DupDecode DupExecute DupMachine DupApplication DupInventory DupAudit)
for m in "${dup_modules[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v MoveXML "${dup_modules[@]/#/OriginalClosure.}"
diff -u evidence/dup-workload-lean.txt "$out/OriginalClosure.DupAudit.log"
python3 dup_mutation.py "$out/MoveXML.lean" "$out/dup-controls"
compile review/round15 Subnormal
for m in AllocatedDup OutputWidth; do compile review/round15 "$m"; done
leanchecker -v Subnormal AllocatedDup OutputWidth
tiny_modules=(Lattice TinyRound TinyAdd TinyWords TinyStep TinyExamples TinyMixed TinyFlags TinyTotal TinyBoundary TinyAudit)
for m in "${tiny_modules[@]}"; do compile review/round16 "$m"; done
leanchecker -v "${tiny_modules[@]}"
for m in TinyWorkload TinyPhysical TinyWorkloadAudit; do compile . "OriginalClosure.$m"; done
leanchecker -v OriginalClosure.TinyWorkload OriginalClosure.TinyPhysical OriginalClosure.TinyWorkloadAudit
diff -u evidence/tiny-workload-lean.txt "$out/OriginalClosure.TinyWorkloadAudit.log"
immediate_modules=(ImmediateFloat ImmediateMove ImmediateApplication ImmediateValues ImmediateAudit)
for m in "${immediate_modules[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v "${immediate_modules[@]/#/OriginalClosure.}"
diff -u evidence/immediate-float-lean.txt "$out/OriginalClosure.ImmediateAudit.log"
python3 immediate_mutation.py "$out/immediate-controls"
overflow_modules=(OverflowRules OverflowRound OverflowAdd OverflowStep OverflowMixed OverflowExamples OverflowMutation OverflowObserve OverflowPhysical OverflowTie OverflowAudit)
for m in "${overflow_modules[@]}"; do compile review/round17 "$m"; done
leanchecker -v "${overflow_modules[@]}"
normal_modules=(TinyAddMachine NormalAddMachine NormalAddAudit NormalVectorMachine NormalVectorAudit)
for m in "${normal_modules[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v "${normal_modules[@]/#/OriginalClosure.}"
diff -u evidence/normal-add-lean.txt "$out/OriginalClosure.NormalAddAudit.log"
diff -u evidence/normal-vector-lean.txt "$out/OriginalClosure.NormalVectorAudit.log"
raw_source_modules=(FiniteGrid FiniteRound RawSpecial RawReturn RawFinite RawCompatible RawMachine RawOrder NaNCount RawAccuracy RawInvalid RawPhysical RawControls RawInexact RawAudit RawExceptional)
for m in "${raw_source_modules[@]}"; do compile review/round18 "$m"; done
leanchecker -v "${raw_source_modules[@]}"
raw_workloads=(RawAddWorkloads StrictFlagHistory RawAddObservation RawAddFFT FirstReadback RawAddAudit)
for m in "${raw_workloads[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v "${raw_workloads[@]/#/OriginalClosure.}"
diff -u evidence/raw-add-workload-lean.txt "$out/OriginalClosure.RawAddAudit.log"
python3 floating_support_source.py "$ARM_XML_ARCHIVE" "$out/AbsentXML.lean"
compile "$out" AbsentXML
support_modules=(FloatingTokens FloatingTerms FloatingAbsence MaskCardinality FloatingCoverage FloatingCensus FloatingApplications FloatingAudit)
for m in "${support_modules[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v AbsentXML "${support_modules[@]/#/OriginalClosure.}"
python3 -c 'import sys,floating_support_rows; from pathlib import Path; floating_support_rows.replayed(Path(sys.argv[1]))' "$out"
vector_observation=(VectorGapFamily VectorGapTokens VectorGapTerms VectorGapTrace VectorGapCount VectorGapObservation
  VectorFirst VectorFirstCertificate VectorFirstReadback VectorObservationAudit)
for m in "${vector_observation[@]}"; do compile . "OriginalClosure.$m"; done
leanchecker -v "${vector_observation[@]/#/OriginalClosure.}"
python3 hol_bridge/physical_emit.py "$out/original-kernels/vector-gap.cert" --tokens > "$out/vector-gap-literals.lean"
python3 hol_bridge/physical_emit.py "$out/original-kernels/vector-gap.cert" --token-module OriginalClosure.VectorGapTokens > "$out/vector-gap-terms.lean"
diff -u OriginalClosure/VectorGapTokens.lean "$out/vector-gap-literals.lean"
diff -u OriginalClosure/VectorGapTerms.lean "$out/vector-gap-terms.lean"
diff -u OriginalClosure/vector-gap.cert "$out/original-kernels/vector-gap.cert"
diff -u evidence/vector-observation-lean.txt "$out/OriginalClosure.VectorObservationAudit.log"
ASL_OUT="$out/early-return" ASL_SNAPSHOT="$out" \
  bash asl/early_return/verify_applications.sh > "$out/early-return-applications.log" 2>&1 ||
  { tail -30 "$out/early-return-applications.log"; exit 1; }
python3 scalar_inventory.py
python3 vector_inventory.py
python3 vector_mutations.py "$out/VectorXML.lean" "$out/vector-controls"
python3 scalar_controls.py "$out/ScalarXML.lean" "$out/scalar-controls"
python3 fft_guard_controls.py "$out/fft-guard-controls"
compile . OriginalClosure.HintCoverage
compile . OriginalClosure.CoverageAudit
leanchecker -v OriginalClosure.HintCoverage OriginalClosure.CoverageAudit
python3 hint_row.py --replayed "$out"
