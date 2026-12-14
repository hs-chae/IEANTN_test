import OriginalClosure.FPControlApplication
namespace RoundThirteen
open FreshFP OriginalClosure OriginalClosure.FPControl SemanticFP
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def nanCaller : Strict.State := {
  pc := 0x400068, x := Array.replicate 32 0,
  v := (Array.replicate 32 0).set! 20 0x7ff8000000000000, flags := 0, fpsr := 0}

private theorem atCompare : Nu.current strictNu strictCode nanCaller=some (.cmp 20 5) := by
  unfold Nu.current
  rw [show strictCode=Strict.decodedNu from Strict.checkedDecode]
  decide +kernel

private theorem outcome : compareEffect 0x7ff8000000000000 0 true 0 0=.done 3 1 := by
  rw [signaling]
  have flush : (RegisterSource.controls 0).flush=false := by rw [RegisterSource.controls_eq]; decide
  simp only [flush,UnpackSource.zero_status,Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false]
  have qnan : (UnpackSource.unpack 0x7ff8000000000000 false).cls=.qnan := by
    rw [UnpackSource.cases64]
    decide +kernel
  simp [qnan,CompareSource.isNaN]

theorem admission_boundary :
    ¬Nu.nuValid nanCaller ∧
    Nu.nuStep nanCaller=none ∧
    ∀ choice, FPControl.nuStep choice nanCaller =
      some {nanCaller with pc:=0x40006c,flags:=3,fpsr:=1} := by
  have a : nanCaller.v[20]! = 0x7ff8000000000000 := by decide
  have b : nanCaller.v[5]! = 0 := by decide
  have invalid : Arm.unpack64 0x7ff8000000000000=none := by decide +kernel
  have old : CompareSource.fixed nanCaller.v[20]! nanCaller.v[5]! = none := by
    rw [CompareSource.fixed,UnpackSource.operand_eq,a,invalid]
    rfl
  have al : (nanCaller.pc.toNat % 4 != 0)=false := by decide
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨⟨d,hd⟩,_⟩ := (show (∃ d, Arm.unpack64 nanCaller.v[20]! = (some d)) ∧
        (∃ d, Arm.unpack64 nanCaller.v[5]! = some d) by simpa [Nu.formatValid,atCompare] using v.1)
    rw [a,invalid] at hd
    contradiction
  · simp [Nu.nuStep,Nu.step,atCompare,al,old] at *
  · intro choice
    have word : Scalar.wordAt strictNu ((nanCaller.pc-strictNu.textBase).toNat/4)=some (regWord 20 5) := by decide +kernel
    have run := reg_run (Scalar.profile choice) 20 5 (regs nanCaller) (by decide) nanCaller.flags nanCaller.fpsr Scalar.el0_open
    change _ = some (Effect.compared (words:=2) (compareEffect nanCaller.v[20]! nanCaller.v[5]! true 0 0)) at run
    rw [a,b,outcome] at run
    simp only [FPControl.nuStep,atCompare,al,Bool.false_eq_true,ite_false,word,cmpStep,
      Option.bind_eq_bind,Option.bind_some,run]
    rfl

#print axioms admission_boundary
end RoundThirteen
