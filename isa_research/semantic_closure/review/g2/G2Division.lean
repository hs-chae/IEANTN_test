import G2Fetch
import LCMClosure.DivisionConsumer

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL LCMClosure LCMClosure.UnsignedDivision
open HOLBridge

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

/-- Use the source/translation fetch before choosing the historical UDIV
    interpreter. Other successfully fetched words retain the established route. -/
noncomputable def divisionTick (a : Reference.State) : Option Reference.State := do
  let w ← AslClosure.memoryFetch a
  if select w then
    let (n,m,d) := fromWord w
    source n m d a
  else NativeStore.tick a

theorem fields (n m d : BitVec 5) :
    select (word n m d) = true ∧ fromWord (word n m d) = (n,m,d) := by
  obtain ⟨_,_,hn,hm,hd⟩ := Division.raw_fields true 2 n m d
  exact ⟨beq_iff_eq.mpr (mask ..),Prod.ext hn (Prod.ext hm hd)⟩

theorem source_dispatch (a : Reference.State) (n m d : BitVec 5)
    (raw : a.mem.fetch32 a.pc = word n m d) :
    divisionTick a = if FetchAllowed a then source n m d a else none := by
  obtain ⟨sel,params⟩ := fields n m d
  rw [divisionTick,source_fetch]
  cases FetchAllowed a <;> simp [raw,sel,params]

theorem exact_division (s : Cpu) (x : FreshA64.State)
    (rel : ArchitecturalEq (FreshTransfer.project s) x) (alignment : Bool)
    (n m d : BitVec 5) (raw : s.mem.read32 s.pc = word n m d) :
    let u := Division.result s (word n m d) false
    let v := FreshA64.exec (.udiv d.toNat n.toNat m.toNat) x
    (divisionTick (Reference.project s) = if CheckedDivision.FetchOK s then
        some (Reference.project u) else none) ∧
    (FreshA64.stepIn (translatedMap s.mem alignment) x = if CheckedDivision.FetchOK s then some v else none) ∧
    ArchitecturalEq (FreshTransfer.project u) v := by
  have image : (Reference.project s).mem.fetch32 (Reference.project s).pc = word n m d :=
    (Reference.load32_project s.mem s.pc).trans raw
  refine ⟨?_,CheckedDivision.step s x rel alignment n m d raw,CheckedDivision.matched_result s x rel n m d⟩
  rw [source_dispatch _ n m d image,produced]
  simp only [projected_fetch]

theorem division_value (a : Reference.State) (n m d : BitVec 5)
    (raw : a.mem.fetch32 a.pc = word n m d) :
    divisionTick a = if FetchAllowed a then
      some ((a.writeX d (if a.readX m == 0 then 0 else a.readX n / a.readX m)).advance) else none := by
  rw [source_dispatch _ n m d raw,source_value]

theorem zero_divisor (a : Reference.State) (n m d : BitVec 5)
    (raw : a.mem.fetch32 a.pc = word n m d) (good : FetchAllowed a = true) (zero : a.readX m = 0) :
    divisionTick a = some ((a.writeX d 0).advance) := by
  rw [division_value _ n m d raw]; simp [good,zero]

private theorem align_bits (a : Reference.Address) :
    a.extractLsb' 0 2 = 0 ↔ Platform.aligned a 4 = true := by
  rw [aligned_iff,←BitVec.toNat_inj]
  rfl

/-- All words and byte maps: the old consumer and the selected source fetch can
    differ only when the four-byte interval exceeds the configured PA range. -/
theorem fetch_repair (a : Reference.State) :
    AslClosure.memoryFetch a = if Platform.fitsPA a.pc 4 then a.fetch else none := by
  rw [source_fetch]
  unfold FetchAllowed Reference.State.fetch
  simp only [align_bits]
  cases Platform.fitsPA a.pc 4 <;> cases Platform.aligned a.pc 4 <;>
    cases a.mem.accessible .fetch a.pc 4 <;> rfl

theorem repair_iff (a : Reference.State) :
    divisionTick a = if Platform.fitsPA a.pc 4 then UnsignedDivision.legacyTick a else none := by
  rw [divisionTick,fetch_repair,UnsignedDivision.legacyTick]
  cases Platform.fitsPA a.pc 4 <;> rfl

/-- The finite binary PC table discharges the repaired bound at every reached site. -/
theorem at_pc (i : Fin 41) (a : Reference.State) (pc : a.pc = BinaryLCM.site i) :
    divisionTick a = UnsignedDivision.legacyTick a := by
  rw [repair_iff,pc,(Platform.sitePlatform i).2,ite_eq_left rfl]

private def highPC : Reference.Address := 0x1000000000000#64

/-- Copy the reached trial's actual four bytes into an executable map at the
    first aligned address beyond the PA range, preserving arbitrary registers. -/
def high (a : Reference.State) : Reference.State :=
  { a with pc := highPC, mem := ⟨fun k =>
      if k = highPC then 0x6d else if k = highPC + 1 then 0x09 else
      if k = highPC + 2 then 0xcc else if k = highPC + 3 then 0x9a else 0,
    fun _ => some ⟨true,false,true⟩⟩ }

theorem high_control (a : Reference.State) :
    let h := high a
    UnsignedDivision.legacyTick h = some ((h.writeX 13 (if h.readX 12 == 0 then 0 else h.readX 11 / h.readX 12)).advance) ∧
    divisionTick h = none ∧ AslClosure.tick h = none := by
  let h := high a
  have old : h.fetch = some (word 11 12 13) := by
    change (high (Reference.project BinaryLCM.initialCpu)).fetch = some (word 11 12 13)
    decide +kernel
  have pa : Platform.fitsPA h.pc 4 = false := by change Platform.fitsPA highPC 4 = false; decide +kernel
  have adm : FetchAllowed h = false := by simp [FetchAllowed,pa]
  change UnsignedDivision.legacyTick h = _ ∧ divisionTick h = none ∧ AslClosure.tick h = none
  refine ⟨?_,by rw [repair_iff,pa]; rfl,by rw [source_tick,adm]; rfl⟩
  rw [UnsignedDivision.legacyTick,old]
  change source 11 12 13 h = _
  rw [source_value]

#print axioms exact_division
#print axioms high_control
end G2Review
