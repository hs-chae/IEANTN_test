import OriginalClosure.VectorExecute
import OriginalClosure.ScalarFetch

namespace OriginalClosure.Vector
open FreshFP SemanticFP

def observed (f : Form) (w : BitVec 32) (choice : Bool) (z : Nat → Fin 2 → UInt64)
    (seed : BitVec 128) (fpsr : Nat) : Option (UInt64 × UInt64 × Nat) := do
  let .write _ result status ← execute (Scalar.profile choice) f w z (by decide) seed fpsr | none
  return (result 0,result 1,status)

theorem observed_eq (f : Form) (d n m : BitVec 5) (choice : Bool) (z : Nat → Fin 2 → UInt64)
    (seed : BitVec 128) (fpsr : Nat) :
    observed f (pack f d n m) choice z seed fpsr =
    (do let (l,ix) ← Arm.sourceBinary (operator f) (z n.toNat 0) (z m.toNat 0)
        let (h,iy) ← Arm.sourceBinary (operator f) (z n.toNat 1) (z m.toNat 1)
        return (l,h,RegisterSource.inexactFPSR (RegisterSource.inexactFPSR fpsr ix) iy)) := by
  cases a : Arm.sourceBinary (operator f) (z n.toNat 0) (z m.toNat 0) with
  | none => simp [observed,execute,resolves,Scalar.profile,Scalar.trap_classification,Scalar.el0_open,loop_two,a]
  | some p =>
    obtain ⟨l,ix⟩ := p
    cases b : Arm.sourceBinary (operator f) (z n.toNat 1) (z m.toNat 1) with
    | none => simp [observed,execute,resolves,Scalar.profile,Scalar.trap_classification,Scalar.el0_open,loop_two,a,b]
    | some p =>
      obtain ⟨h,iy⟩ := p
      simp [observed,execute,resolves,Scalar.profile,Scalar.trap_classification,Scalar.el0_open,loop_two,a,b,vector_write]

def fromOp : Float64.BinOp → Option Form | .add => some .add | .mul => some .mul | _ => none

def tableTag (f : Form) (op : Option FFTCore.Instr) : Bool :=
  match op with
  | some (.bin b _ _ _ true) => fromOp b == some f
  | _ => false

def fieldsMatch (raw : Option (BitVec 32)) (f : Form) (d n m : Nat) : Bool :=
  raw==some (pack f (BitVec.ofNat 5 d) (BitVec.ofNat 5 n) (BitVec.ofNat 5 m)) && d<32 && n<32 && m<32

def wordRow (raw : Option (BitVec 32)) (op : Option FFTCore.Instr) : Bool :=
  let kinds := (raw.any (physical .add) == tableTag .add op) && (raw.any (physical .mul) == tableTag .mul op)
  kinds && match op with
    | some (.bin b d n m true) => (fromOp b).any fun f => fieldsMatch raw f d n m
    | _ => true

def row (im : Image) (i : Nat) (op : Option FFTCore.Instr) := wordRow (Scalar.wordAt im i) op

def run (raw : Option (BitVec 32)) (f : Form) (choice : Bool) (z : Nat → Fin 2 → UInt64)
    (seed : BitVec 128) (fpsr : Nat) : Option (UInt64 × UInt64 × Nat) :=
  raw.bind fun w => observed f w choice z seed fpsr

theorem matched {raw f d n m} (good : fieldsMatch raw f d n m=true) (choice : Bool) (z : Nat → Fin 2 → UInt64)
    (seed : BitVec 128) (fpsr : Nat) :
    run raw f choice z seed fpsr =
      (do let (l,ix) ← Arm.sourceBinary (operator f) (z n 0) (z m 0)
          let (h,iy) ← Arm.sourceBinary (operator f) (z n 1) (z m 1)
          return (l,h,RegisterSource.inexactFPSR (RegisterSource.inexactFPSR fpsr ix) iy)) := by
  simp only [fieldsMatch,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  obtain ⟨⟨⟨bytes,hd⟩,hn⟩,hm⟩ := good
  have n' : (BitVec.ofNat 5 n).toNat=n := Nat.mod_eq_of_lt hn
  have m' : (BitVec.ofNat 5 m).toNat=m := Nat.mod_eq_of_lt hm
  simp [run,bytes,observed_eq,n',m']

end OriginalClosure.Vector
