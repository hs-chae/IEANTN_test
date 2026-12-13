import FamilyAction

namespace HOLBridge.VariableShift
open Arm64 HOLBridge.StatePorts

def shifted (op : ShiftType) (x y : BitVec n) : BitVec n :=
  let k := y.toNat % n
  match op with
  | .LSL => x <<< k
  | .LSR => x >>> k
  | .ASR => x.sshiftRight k
  | .ROR => x.rotateRight k

def digit (op : ShiftType) (x y : BitVec n) (i : Nat) : Bool :=
  let k := y.toNat % n
  match op with
  | .LSL => decide (k≤i) && decide (i<n) && x.getLsbD (i-k)
  | .LSR => x.getLsbD (i+k)
  | .ASR => if i+k<n then x.getLsbD (i+k) else decide (i<n) && x.getLsbD (n-1)
  | .ROR => if i+k<n then x.getLsbD (i+k) else decide (i<n) && x.getLsbD (i+k-n)

theorem shift_digits (op : ShiftType) (x y : BitVec n) (pos : 0<n) (i : Nat) :
    (shifted op x y).getLsbD i=digit op x y i := by
  let k := y.toNat % n
  have bound : k<n := Nat.mod_lt _ pos
  cases op
  case LSL =>
    change (x <<< k).getLsbD i = (decide (k≤i) && decide (i<n) && x.getLsbD (i-k))
    rw [BitVec.getLsbD_shiftLeft]
    have test : (!decide (i<k)) = decide (k≤i) := by
      by_cases h : i<k
      · simp [h,show ¬k≤i by omega]
      · simp [h,show k≤i by omega]
    rw [test,Bool.and_comm (decide (i<n)) (decide (k≤i))]
  case LSR =>
    change (x >>> k).getLsbD i = x.getLsbD (i+k)
    rw [BitVec.getLsbD_ushiftRight,Nat.add_comm]
  case ASR =>
    change (x.sshiftRight k).getLsbD i = if i+k<n then x.getLsbD (i+k) else decide (i<n) && x.getLsbD (n-1)
    rw [BitVec.getLsbD_sshiftRight,Nat.add_comm k,BitVec.msb_eq_getLsbD_last]
    by_cases inside : i+k<n
    · simp [inside,show ¬n≤i by omega]
    · by_cases ix : i<n <;> simp_all <;> omega
  case ROR =>
    change (x.rotateRight k).getLsbD i = if i+k<n then x.getLsbD (i+k) else decide (i<n) && x.getLsbD (i+k-n)
    rw [BitVec.getLsbD_rotateRight_of_lt bound]
    by_cases inside : i+k<n
    · simp [inside,show i<n-k by omega,Nat.add_comm]
    · simp [inside,show ¬i<n-k by omega,show i-(n-k)=i+k-n by omega]

def bitTypes : String → Type
  | "A" => Nat → Prop
  | _ => Prop

def bitGraph (op : ShiftType) (x y z : BitVec n) : Prop :=
  frame.eval (Env.nil (φ := bitTypes)) (fun i => z.getLsbD i=true) (fun i => digit op x y i=true) True True

theorem bitGraph_iff (op : ShiftType) (x y z : BitVec n) (pos : 0<n) :
    bitGraph op x y z ↔ z=shifted op x y := by
  refine (Logic.frame_iff bitTypes (fun i => z.getLsbD i=true) (fun i => digit op x y i=true) True True).trans ?_
  constructor
  · rintro ⟨h,_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [shift_digits op x y pos]
    have eq := congrFun h i
    change (z.getLsbD i=true)=(digit op x y i=true) at eq
    cases a : z.getLsbD i <;> cases b : digit op x y i <;> simp_all
  · rintro rfl
    exact ⟨funext (fun i => congrArg (·=true) (shift_digits op x y pos i)),rfl⟩

#print axioms shift_digits
#print axioms bitGraph_iff
end HOLBridge.VariableShift
