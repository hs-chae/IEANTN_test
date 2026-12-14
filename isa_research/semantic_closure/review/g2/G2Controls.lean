import G2Application

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL LCMClosure LCMClosure.UnsignedDivision

/-- Synthetic state with the actual trial encoding at a chosen address. Only a
    selected byte of the fetched interval can lose permission. -/
def trialFixture (a : Reference.State) (base : Address) (deny : Option (Fin 4)) : Reference.State :=
  {a with pc := base, x := fun _ => 0, mem := ⟨fun k =>
    if k = base then 0x6d else if k = base+1 then 0x09 else
    if k = base+2 then 0xcc else if k = base+3 then 0x9a else 0,
    fun k => some ⟨true,false, !(deny.any (fun j => k == base + BitVec.ofNat 64 j.val))⟩⟩}

private def seed := Reference.project BinaryLCM.initialCpu
private def lastPC : Address := 0xfffffffffffc#64

theorem every_denied_byte (a : Reference.State) (j : Fin 4) :
    let v := trialFixture a lastPC (some j)
    AslClosure.tick v = none ∧ divisionTick v = none := by
  let v := trialFixture a lastPC (some j)
  have bad : FetchAllowed v = false := by
    change FetchAllowed (trialFixture seed lastPC (some j)) = false
    revert j; decide +kernel
  have raw : v.mem.fetch32 v.pc = word 11 12 13 := by
    change (trialFixture seed lastPC none).mem.fetch32 lastPC = word 11 12 13
    decide +kernel
  constructor
  · rw [source_tick,bad]; rfl
  · rw [source_dispatch _ 11 12 13 raw,bad]; rfl

theorem final_aligned_word (a : Reference.State) :
    let v := trialFixture a lastPC none
    divisionTick v = some ((v.writeX 13 0).advance) ∧ ((v.writeX 13 0).advance).pc = 0x1000000000000#64 := by
  let v := trialFixture a lastPC none
  have raw : v.mem.fetch32 v.pc = word 11 12 13 := by
    change (trialFixture seed lastPC none).mem.fetch32 lastPC = word 11 12 13
    decide +kernel
  have good : FetchAllowed v = true := by
    change FetchAllowed (trialFixture seed lastPC none) = true
    decide +kernel
  exact ⟨zero_divisor v 11 12 13 raw good rfl,rfl⟩

theorem only_alignment_fails (a : Reference.State) :
    let v := trialFixture a 1 none
    Platform.fitsPA v.pc 4 = true ∧ v.mem.accessible .fetch v.pc 4 = true ∧
      AslClosure.tick v = none ∧ divisionTick v = none := by
  let v := trialFixture a 1 none
  have raw : v.mem.fetch32 v.pc = word 11 12 13 := by
    change (trialFixture seed 1 none).mem.fetch32 1 = word 11 12 13
    decide +kernel
  have bad : FetchAllowed v = false := by
    change FetchAllowed (trialFixture seed 1 none) = false
    decide +kernel
  exact ⟨rfl,rfl,by rw [source_tick,bad]; rfl,by rw [source_dispatch _ 11 12 13 raw,bad]; rfl⟩

#print axioms every_denied_byte
#print axioms final_aligned_word
#print axioms only_alignment_fails
end G2Review
