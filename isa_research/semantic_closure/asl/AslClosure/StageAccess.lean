import AslClosure.StagePermission
import ASL.Architecture

namespace AslClosure.Ports.Stage.Permission
open BinaryLCM.Reference

/-- A flat mapping can request write-only data. EL0 AP encodings granting
writes also grant reads. Such bytes keep the explicit byte-permission port. -/
def encoding (p : Protection) : Option Bits :=
  let mayWrite := p.write && !p.execute
  if mayWrite && !p.read then none else
    some ⟨if mayWrite then 3 else if p.read then 7 else 1,!p.execute,false⟩

theorem write_implies_read (b : Bits) (wxn : Bool) :
    allowed b wxn .write = true → allowed b wxn .read = true := by
  obtain ⟨ap,x,y⟩ := b
  exact (by decide +kernel : ∀ v : BitVec 3, (v.extractLsb' 1 2 == 1) = true → v.getLsbD 1 = true) ap

def byte (kind : Memory.Access) (p : Option Protection) : Bool :=
  match p with
  | none => false
  | some flags =>
    match encoding flags with
    | none => Memory.permits kind p
    | some bits => execute bits true kind == some .clear

theorem byte_eq (kind : Memory.Access) (p : Option Protection) :
    byte kind p = Memory.permits kind p := by
  cases p with
  | none => cases kind <;> rfl
  | some p =>
    obtain ⟨r,w,x⟩ := p
    cases r <;> cases w <;> cases x <;> cases kind <;>
      simp [byte,encoding,result,allowed,Memory.permits]

def region (m : Memory) (kind : Memory.Access) (a : Address) : Nat → Bool
  | 0 => true
  | n+1 => byte kind (m.protection a) && region m kind (a+1) n

theorem region_eq (m : Memory) (kind : Memory.Access) (a : Address) (n : Nat) :
    region m kind a n = m.accessible kind a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [region,Memory.accessible,byte_eq,ih]

end AslClosure.Ports.Stage.Permission
