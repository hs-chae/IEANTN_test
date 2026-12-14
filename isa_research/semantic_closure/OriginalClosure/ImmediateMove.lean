import OriginalClosure.ImmediateFloat

namespace OriginalClosure.ImmediateFloat
open FreshFP
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def classDiagram := FPControl.diagram MoveXML.classImm []
theorem class_mask : classDiagram.map (fun d => d.code)=some ⟨0xff201fe0,0x1e201000⟩ := by cbv

def double := layout.get (by rw [source_mask]; rfl)

def fields (w : BitVec 32) : Option (BitVec 8 × Fin 32) := do
  guard (w &&& BitVec.ofNat 32 double.code.mask=BitVec.ofNat 32 double.code.value)
  let (_,imm,_) ← double.fields.find? (fun x => x.1=="imm8")
  let (_,dest,_) ← double.fields.find? (fun x => x.1=="Rd")
  return (w.extractLsb' imm 8,(w.extractLsb' dest 5).toFin)

def pack (imm : BitVec 8) (d : BitVec 5) : BitVec 32 := 243#11 ++ imm ++ 128#8 ++ d

private theorem fieldBit (w : BitVec 32) (base len i : Nat) (h : i<len) :
    (w.extractLsb' base len).extractLsb' i 1=w.extractLsb' (base+i) 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain rfl : j=0 := by omega
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_lt_succ,decide_true,Bool.true_and,Nat.add_zero,h]

private theorem fixed (imm : BitVec 8) (d : BitVec 5) :
    pack imm d &&& 0xffe01fe0#32=0x1e601000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> unfold pack <;> bv_normalize

theorem members (w : BitVec 32) :
    (w &&& 0xffe01fe0#32=0x1e601000#32) ↔ w=pack (w.extractLsb' 13 8) (w.extractLsb' 0 5) := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have bits := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    interval_cases i <;> unfold pack <;> bv_normalize <;>
      simp_all [beq_iff_eq] <;> simp (disch := decide) [fieldBit] at *
  · intro eq
    conv_lhs => rw [eq]
    exact fixed _ _

theorem decode (w : BitVec 32) :
    fields w=if w &&& 0xffe01fe0#32=0x1e601000#32 then some (w.extractLsb' 13 8,(w.extractLsb' 0 5).toFin) else none := by
  simp only [fields,double,source_mask,Option.get_some]
  by_cases h : w &&& 0xffe01fe0#32=0x1e601000#32 <;>
    simp [h,guard]

theorem packed_fields (imm : BitVec 8) (d : BitVec 5) : fields (pack imm d)=some (imm,d.toFin) := by
  rw [decode]
  have eq := fixed imm d
  have i : (pack imm d).extractLsb' 13 8=imm := by unfold pack; bv_normalize
  have r : (pack imm d).extractLsb' 0 5=d := by unfold pack; bv_normalize
  simp [eq,i,r]

inductive Outcome (words : Nat) where
  | trap (target : Fin 4)
  | write (dest : Fin 32) (value : Fin words → UInt64) (status : Nat)

def execute {words} (spec : Scalar.Setup) (w : BitVec 32) (regs : Fin 32 → Fin words → UInt64) (status : Nat) :
    Option (Outcome words) := do
  let (imm,d) ← fields w
  let size ← width false 1
  let v ← (expanded imm size).map Nat.toUInt64
  let () ← body
  if let some target := Scalar.trapTarget spec.controls then return .trap target
  return .write d (Scalar.writeZ (regs d) v spec.sve spec.zeroUpper spec.vl) status

theorem instruction {words} (spec : Scalar.Setup) (imm : BitVec 8) (d : BitVec 5)
    (regs : Fin 32 → Fin words → UInt64) (status : Nat) :
    execute spec (pack imm d) regs status=
      match Scalar.expectedTarget spec.controls with
      | some level => some (.trap level)
      | none => some (.write d.toFin (Scalar.writeZ (regs d.toFin) (Strict.expandImm imm.toNat)
          spec.sve spec.zeroUpper spec.vl) status) := by
  cases t : Scalar.expectedTarget spec.controls <;>
    simp [execute,packed_fields,(formats false).2.1,all_double,source.2.2,Scalar.trap_classification,t]

def tick (choice : Bool) (raw : Option (BitVec 32)) (s : Strict.State) : Option Strict.State := do
  let w ← raw
  guard (s.pc.toNat%4=0)
  let .write d value status ← execute (Scalar.profile choice) w (fun i (_ : Fin 1) => s.v[i.val]!) s.fpsr | none
  return {s with pc:=s.pc+4,v:=s.v.set! d.val (value 0),fpsr:=status}

theorem same_tick (choice : Bool) (imm : BitVec 8) (d : BitVec 5) (s : Strict.State) :
    tick choice (some (pack imm d)) s =
      if s.pc.toNat%4=0 then some {s with pc:=s.pc+4,v:=s.v.set! d.toNat (Strict.expandImm imm.toNat)} else none := by
  by_cases al : s.pc.toNat%4=0 <;> cases choice <;>
    simp [tick,al,instruction,Scalar.profile,Scalar.el0_open,Scalar.writeZ_classification]

end OriginalClosure.ImmediateFloat
