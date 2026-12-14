import OriginalClosure.FloatingAbsence
import OriginalClosure.FPControlDecode
import OriginalClosure.ScalarRawInventory
import OriginalClosure.VectorInventory
import OriginalClosure.ImmediateValues
import AbsentXML

namespace OriginalClosure.FloatingAbsence
open HOLBridge HOLBridge.Physical HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt)

def variations : String → List Cube
  | "fadd_float" => [.scalarAdd]
  | "fsub_float" => [.scalarSub]
  | "fmul_float" => [.scalarMul]
  | "fdiv_float" => [.scalarDiv]
  | "fadd_advsimd" => [.vectorAdd,.halfAdd]
  | "fmul_advsimd_vec" => [.vectorMul,.halfMul]
  | "fmov_float_imm" => [.immediate]
  | "fcmpe_float" => [.signalingCompare]
  | _ => []

abbrev Entry := String × String × List AbsentXML.Box × List AbsentXML.Box

def diagram (e : Entry) := FPControl.diagram e.2.2.1 e.2.2.2

def covers (e : Scalar.Encoding) (c : Cube) : Bool :=
  (BitVec.ofNat 32 e.mask &&& mask c == mask c) && (BitVec.ofNat 32 e.value &&& mask c == value c)

def choose (entry : Entry) : Option Cube := do
  let layout ← diagram entry
  (variations entry.1).find? (covers layout.code)

set_option maxRecDepth 131072
set_option cbv.maxSteps 12000000
set_option maxHeartbeats 10000000

theorem complete : AbsentXML.encodings.length=25 ∧ AbsentXML.encodings.all (fun e => (choose e).isSome)=true := by cbv

theorem words {entry : Entry} (present : entry∈AbsentXML.encodings) {e : FPControl.Diagram}
    (bound : diagram entry=some e) {w : BitVec 32}
    (fetch : w &&& BitVec.ofNat 32 e.code.mask=BitVec.ofNat 32 e.code.value) :
    ∃ c ∈ variations entry.1, domain c w := by
  have h := List.all_eq_true.mp complete.2 entry present
  simp only [choose,bound,Option.bind_some] at h
  cases sel : (variations entry.1).find? (covers e.code) with
  | none => simp [sel] at h
  | some c =>
    have ok := List.find?_some sel
    obtain ⟨m,v⟩ := Bool.and_eq_true_iff.mp ok
    have m' := beq_iff_eq.mp m
    have v' := beq_iff_eq.mp v
    refine ⟨c,List.mem_of_find?_eq_some sel,?_⟩
    change w &&& mask c=value c
    calc
      _ = w &&& (BitVec.ofNat 32 e.code.mask &&& mask c) := by rw [m']
      _ = (w &&& BitVec.ofNat 32 e.code.mask) &&& mask c := (BitVec.and_assoc ..).symm
      _ = value c := by rw [fetch]; exact v'

/-- On every encoding from the source diagrams, no choice of the other two
    transition relations can yield a successor common to all three machines. -/
theorem full_form {entry : Entry} (present : entry∈AbsentXML.encodings) {e : FPControl.Diagram}
    (bound : diagram entry=some e) {w : BitVec 32} {s : State}
    (matchesWord : w &&& BitVec.ofNat 32 e.code.mask=BitVec.ofNat 32 e.code.value)
    (image : bytesAt s.arch w) : ∃ c ∈ variations entry.1, unavailable c s := by
  obtain ⟨c,member,hit⟩ := words present bound matchesWord
  exact ⟨c,member,fetched c image hit⟩

def cubes : List Cube := [.scalarAdd,.scalarSub,.scalarMul,.scalarDiv,.vectorAdd,.halfAdd,
  .vectorMul,.halfMul,.immediate,.signalingCompare]

def separated (x y : Cube) : Bool := ((value x ^^^ value y) &&& (mask x &&& mask y)) != 0

theorem disjoint_cubes : cubes.Pairwise (fun x y => separated x y=true) := by decide +kernel

end OriginalClosure.FloatingAbsence
