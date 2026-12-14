import OriginalClosure.FPControlWords
import SemanticFP.RegisterSource
import SemanticFP.CompareSource
import SemanticFP.UnpackCorrespondence

namespace OriginalClosure.FPControl
open SemanticFP Procedure UnpackSource

private def zeroExponent : Reader Nat := do
  expect 0 (tokens! "bits ( N ) FPZero ( bit sign )")
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  let e ← nat (← one 4 (tokens! "constant integer E = ( if N == 16 then 5 elsif N == 32 then 8 else ? ) ;"))
  expect 4 (tokens! "constant integer F = N - ( E + 1 ) ;")
  expect 4 (tokens! "exp = Zeros ( E ) ;")
  expect 4 (tokens! "frac = Zeros ( F ) ;")
  expect 4 (tokens! "return sign : exp : frac ;")
  return e

theorem zero_source : readAll zeroExponent ControlXML.fpZero=some 11 := by cbv

def fpZero (sign : Bool) : UInt64 :=
  let e := (readAll zeroExponent ControlXML.fpZero).get (by rw [zero_source]; rfl)
  UInt64.ofNat ((sign.toNat <<< e) <<< (64-(e+1)))

theorem positive_zero : fpZero false=0 := by simp [fpZero,zero_source]

inductive Comparison where
  | done (flags fpsr : Nat)
  | trap (exception : StatusSource.Exception) (priorFPSR : Nat)
  deriving DecidableEq, Repr

/-- Stop at entry to implementation-defined trap handling, retaining all prior sticky updates. -/
def event (requested : Bool) (e : StatusSource.Exception) (fpcr : UInt32) (fpsr : Nat)
    (next : Nat → Comparison) : Option Comparison :=
  if requested then do
    match ← RegisterSource.a64 e fpcr fpsr with
    | .implementationDefinedTrap => return .trap e fpsr
    | .a64 v => return next v
    | .a32 _ => none
  else some (next fpsr)

theorem event_total (requested : Bool) (e : StatusSource.Exception) (fpcr : UInt32) (fpsr : Nat)
    (next : Nat → Comparison) :
    event requested e fpcr fpsr next = some (if requested then
      if fpcr.toNat.testBit (StatusSource.bitPosition e+8) then .trap e fpsr
      else next (fpsr ||| (1 <<< StatusSource.bitPosition e)) else next fpsr) := by
  cases requested <;> cases h : fpcr.toNat.testBit (StatusSource.bitPosition e+8) <;>
    simp [event,RegisterSource.a64_eq,StatusSource.process_eq,h]

def applyEvent (requested : Bool) (e : StatusSource.Exception) (fpcr : UInt32) (fpsr : Nat)
    (next : Nat → Comparison) : Comparison :=
  (event requested e fpcr fpsr next).get (by rw [event_total]; rfl)

theorem apply_eq (requested : Bool) (e : StatusSource.Exception) (fpcr : UInt32) (fpsr : Nat)
    (next : Nat → Comparison) :
    applyEvent requested e fpcr fpsr next = (if requested then
      if fpcr.toNat.testBit (StatusSource.bitPosition e+8) then .trap e fpsr
      else next (fpsr ||| (1 <<< StatusSource.bitPosition e)) else next fpsr) := by
  simp [applyEvent,event_total]

def compareEffect (x y : UInt64) (signal : Bool) (fpcr : UInt32) (fpsr : Nat) : Comparison :=
  let fz := (RegisterSource.controls fpcr).flush
  let a := unpack x fz
  let b := unpack y fz
  let pair := CompareSource.full a b signal
  applyEvent a.inputDenorm .denorm fpcr fpsr fun first =>
    applyEvent b.inputDenorm .denorm fpcr first fun second =>
      applyEvent pair.2 .invalid fpcr second (.done pair.1)

private theorem combine_denorm (a b : Bool) (fpcr : UInt32) (s : Nat) (next : Nat → Comparison) :
    applyEvent a .denorm fpcr s (fun t => applyEvent b .denorm fpcr t next) =
    applyEvent (a || b) .denorm fpcr s next := by
  cases a <;> cases b <;> simp [apply_eq,StatusSource.bitPosition,Nat.or_assoc]
  split <;> simp_all

/-- Applies to every binary64 bit pattern, all raw FPCR values, and arbitrary initial FPSR.
    The order matters when a flushed input accompanies a NaN. -/
theorem signaling (x y : UInt64) (fpcr : UInt32) (s : Nat) :
    let fz := (RegisterSource.controls fpcr).flush
    let a := unpack x fz
    let b := unpack y fz
    let denorm := a.inputDenorm || b.inputDenorm
    let nan := CompareSource.isNaN a.cls || CompareSource.isNaN b.cls
    let prior := if denorm then s ||| 128 else s
    compareEffect x y true fpcr s =
      if denorm && fpcr.toNat.testBit 15 then .trap .denorm s
      else if nan then
        if fpcr.toNat.testBit 8 then .trap .invalid prior else .done 3 (prior ||| 1)
      else .done (if a.value=b.value then 6 else if a.value<b.value then 8 else 2) prior := by
  dsimp only
  simp only [compareEffect]
  rw [combine_denorm,CompareSource.full_eq]
  split <;> simp [apply_eq,StatusSource.bitPosition] <;> split_ifs <;> simp_all

/-- At FPCR=0 the event calculation agrees with the previously admitted finite comparison. -/
theorem fixed_restrict (x y : UInt64) (s : Nat) :
    (do let _ ← UnpackSource.operand x
        let _ ← UnpackSource.operand y
        match compareEffect x y true 0 s with
        | .done f t => some (f,t)
        | .trap .. => none) = (CompareSource.fixed x y).map (fun f => (f,s)) := by
  rw [CompareSource.fixed]
  simp only [UnpackSource.operand_eq]
  cases ax : Arm.unpack64 x with
  | none => rfl
  | some a =>
    cases by' : Arm.unpack64 y with
    | none => rfl
    | some b =>
      obtain ⟨ac,av⟩ := accepted_value ax
      obtain ⟨bc,bv⟩ := accepted_value by'
      have flush : (RegisterSource.controls 0).flush=false := by rw [RegisterSource.controls_eq]; rfl
      simp only [signaling,flush,zero_status,CompareSource.full_eq]
      rcases ac with ac|ac <;> rcases bc with bc|bc <;>
        simp [ac,bc,CompareSource.isNaN]

end OriginalClosure.FPControl
