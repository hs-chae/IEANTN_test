import G2Fetch

namespace G2Review
open BinaryLCM BinaryLCM.Reference BinaryLCM.ASL BinaryLCM.ASL.Platform BinaryLCM.ASL.Offside

set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

private theorem unaligned_check (a : Address) (bad : aligned a 8 = false) :
    checkAlignment a 8 "AccType_NORMAL" = none := by
  rw [checkAlignment,align_parsed,alignmentFromSource_eq _ _ (by decide),bad]; rfl

private theorem rejected_single (m : Reference.Memory) (a : Address) (v : BitVec 64)
    (al : aligned a 8 = true) (bad : (fitsPA a 8 && m.accessible .write a 8) = false) :
    singleWrite m a v = none := by
  rw [singleWrite,memSingleWrite_parsed,alignmentFromSource_eq _ _ (by decide),al,translated_eq,stage1,bad]
  rfl

open Lean Elab Tactic in
elab "unfoldMemService" : tactic => do
  let name := mkIdent ((Name.num `_private.ASL.PlatformMemory 0) ++ `BinaryLCM.ASL.Platform.memService)
  evalTactic (← `(tactic| unfold $name:ident))

/-- Evaluate the released write service at all addresses and arbitrary mappings,
    including every fault and the exact eight-byte result when it succeeds. -/
theorem write_total (m : Reference.Memory) (a : Address) (v : BitVec 64) :
    memWrite m a v = if aligned a 8 && fitsPA a 8 && m.accessible .write a 8 then some (m.write64 a v) else none := by
  cases al : aligned a 8 with
  | false =>
    rw [memWrite,memWrite_parsed,bigEndian_eq,unaligned_check a al]
    rfl
  | true =>
    cases ok : (fitsPA a 8 && m.accessible .write a 8) with
    | true =>
      obtain ⟨hp,hw⟩ := Bool.and_eq_true_iff.mp ok
      simp [hp,hw,memWrite_eq m a v al hp hw]
    | false =>
      rw [memWrite,memWrite_parsed,bigEndian_eq,checkAlignment8_eq _ al]
      have denied := rejected_single m a v al ok
      unfoldMemService
      simp [memWriteCode,Code.run,Lexer.decimal,denied,guard,Configuration.noNV2,ok]

/-- The rebuilt interpreter uses this same total write law, including every
    failed alignment, translation and permission check. -/
theorem source_write_total (m : Reference.Memory) (a : Address) (v : BitVec 64) :
    AslClosure.memoryWrite m a v =
      if aligned a 8 && fitsPA a 8 && m.accessible .write a 8 then some (m.write64 a v) else none := by
  rw [AslClosure.memoryWrite_original,write_total]

#print axioms source_write_total
#print axioms write_total
end G2Review
