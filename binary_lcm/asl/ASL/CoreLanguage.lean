import ASL.ShiftZero
import ASL.PlatformRegisters
import ASL.OperationSource
import ASL.DecodeLocals
import ASL.PlatformControl
import ASL.ArithmeticCorrespondence
import ASL.Control
import ASL.Relation

/-! Register and direct-branch Execute bodies. Static Decode locals are separate
from dynamic temporaries. A residual command is validated against the complete
source control tree. Unknown calls or reached unsupported forms reject. -/
namespace BinaryLCM.ASL.CoreLanguage
open BinaryLCM.Reference
abbrev Tokens := Lexer.Tokens
abbrev Env := Local.Env

private def num (e : Env) (k : String) : Option Nat := do
  if let some n := Lexer.decimal k then return n
  let some (.num n) := e.lookup k | none
  return n

private def reg (e : Env) (k : String) : Option Register := do
  let n ← num e k
  guard (n < 32)
  return BitVec.ofNat 5 n

private def bits (e : Env) (k : String) : Option (Nat × Nat) := do
  let some (.bits w v) := e.lookup k | none
  return (w,v)

private def flag (e : Env) (k : String) : Option Bool := do
  let some (.flag b) := e.lookup k | none
  return b

private def sym (e : Env) (k : String) : Option String := do
  let some (.enum s) := e.lookup k | none
  return s

inductive Expr
  | tmp (name : String)
  | lit (v : BitVec 64)
  | x (i : Register)
  | shifted (i : Register)
  | zeros (size : Nat)
  | sp
  | pc
  | add (a b : Expr)
  | not (a : Expr)
  | or (a b : Expr)
  | insert (base value : Expr) (pos width size : Nat)
  deriving DecidableEq, Repr

inductive Test
  | fixed (b : Bool)
  | condition (code : BitVec 4)
  | zero (a : Expr) (wantZero : Bool)
  deriving DecidableEq, Repr

inductive Atom
  | skip
  | clear (name : String)
  | assign (name : String) (value : Expr)
  | sum (val flags : String) (x y ci : Expr)
  | writeFlags (value : Expr)
  | writeX (i : Register) (size : Nat) (value : Expr)
  | writeSP (value : Expr)
  | branch (target : Expr)
  deriving DecidableEq, Repr

structure Frame where
  arch : State
  tmp : String → Option (BitVec 64) := fun _ => none
  branched : Bool := false

def Frame.bind (s : Frame) (name : String) (v : Option (BitVec 64)) : Frame :=
  {s with tmp := fun k => if k = name then v else s.tmp k}

def sourceZeros (size : Nat) : Option (BitVec 64) := do
  guard (size ≤ 64)
  let fill ← Carry.parseZero Inputs.isZero Inputs.zeros Inputs.replicate
  return (Carry.repeatBit fill size).zeroExtend 64

theorem sourceZeros_eq {w : Nat} (h : w ≤ 64) : sourceZeros w = some 0 := by
  simp [sourceZeros,Carry.zero_source,h,guard]

private def insertBits {w : Nat} (a b : BitVec w) (pos width : Nat) : BitVec w :=
  let mask := (1#w <<< width) - 1
  (a &&& ~~~(mask <<< pos)) ||| ((b &&& mask) <<< pos)

def Expr.eval (s : Frame) : Expr → Option (BitVec 64)
  | .tmp k => s.tmp k
  | .lit v => some v
  | .x i => Platform.readRegister s.arch i 64
  | .shifted i => ShiftZero.run (Platform.readRegister s.arch i 64) "ShiftType_LSL" 0
  | .zeros w => sourceZeros w
  | .sp => some s.arch.sp
  | .pc => Platform.readPC s.arch
  | .add a b => return (← a.eval s) + (← b.eval s)
  | .not a => return ~~~(← a.eval s)
  | .or a b => return (← a.eval s) ||| (← b.eval s)
  | .insert a b pos width size => do
    let x ← a.eval s
    let y ← b.eval s
    if size == 32 then
      return (insertBits (x.truncate 32) (y.truncate 32) pos width).zeroExtend 64
    guard (size == 64)
    return insertBits x y pos width

/-- A source-defined function is called via its relational semantics. Uniqueness
and existence hold for every input; its computed summary can be used in proofs. -/
noncomputable def sumCall (x y : BitVec 64) (c : Bool) : BitVec 64 × BitVec 4 :=
  Classical.choose (show ∃ out, Carry.Official x y c out from
    ⟨_, (Carry.official_iff x y c _).2 rfl⟩)

theorem sumCall_eq (x y : BitVec 64) (c : Bool) :
    sumCall x y c = Carry.encodeDM (Arm64.AddWithCarry64 x y c) :=
  (Carry.official_dm64 x y c _).1 (Classical.choose_spec _)

noncomputable def condCall (x : Control.Inputs) : Bool :=
  Classical.choose (show ∃ b, Control.SourceRuns x b from
    ⟨_, (Control.condition_agreement x _).2 rfl⟩)

theorem condCall_eq (x : Control.Inputs) : condCall x =
    Arm64.ConditionHolds (Arm64.CondCode.ofBits x.condition) ⟨x.n,x.z,x.c,x.v⟩ :=
  (Control.condition_agreement x _).1 (Classical.choose_spec _)

noncomputable def Test.eval (s : Frame) : Test → Option Bool
  | .fixed b => some b
  | .condition cc =>
    let f := s.arch.flags
    some (condCall ⟨cc,f.n,f.z,f.c,f.v⟩)
  | .zero a z => return ((← a.eval s) == (← sourceZeros 64)) == z

/-- The platform supplies the implementation of the ASL BranchTo helper. -/
abbrev Jump := State → BitVec 64 → Option State

noncomputable def Atom.eval (jump : Jump) (s : Frame) : Atom → Option Frame
  | .skip => some s
  | .clear name => some (s.bind name none)
  | .assign name a => return s.bind name (some (← a.eval s))
  | .sum name flags x y carry => do
    let c ← carry.eval s
    guard (c == 0 || c == 1)
    let p := sumCall (← x.eval s) (← y.eval s) (c == 1)
    return (s.bind name (some p.1)).bind flags (some (p.2.zeroExtend 64))
  | .writeFlags e => do
    let f ← e.eval s
    return {s with arch := s.arch.writeFlags ⟨f.getLsbD 3,f.getLsbD 2,f.getLsbD 1,f.getLsbD 0⟩}
  | .writeX i w e => do
    let v ← e.eval s
    if w == 64 then return {s with arch := ← Platform.writeRegister s.arch i 64 v}
    guard (w == 32)
    return {s with arch := ← Platform.writeRegister s.arch i 32 ((v.truncate 32).zeroExtend 64)}
  | .writeSP e => do return {s with arch := {s.arch with sp := ← e.eval s}}
  | .branch e => do return {s with arch := ← jump s.arch (← e.eval s), branched := true}

inductive Cmd
  | skip | atom (a : Atom) | seq (a b : Cmd) | branch (t : Test) (a b : Cmd)
  deriving DecidableEq, Repr

noncomputable def Cmd.run (j : Jump) (s : Frame) : Cmd → Option Frame
  | .skip => some s
  | .atom a => a.eval j s
  | .seq a b => do b.run j (← a.run j s)
  | .branch t a b => do if ← t.eval s then a.run j s else b.run j s

def finish (s : Frame) : State := if s.branched then s.arch else s.arch.advance

private def var (e : Env) (k : String) : Option Expr := do
  if let some (w,v) := bits e k then
    guard (w ≤ 64); return .lit (BitVec.ofNat 64 v)
  if let some (_,v) := Lexer.literal k then return .lit (BitVec.ofNat 64 v)
  return .tmp k

private def expr (e : Env) : Tokens → Option Expr
  | [k] => var e k
  | ["NOT","(",k,")"] => return .not (← var e k)
  | [a,"OR",b] => return .or (← var e a) (← var e b)
  | ["Zeros","(",")"] => return .zeros (← num e "datasize")
  | ["X","[",i,"]"] => return .x (← reg e i)
  | ["SP","[","]"] => return .sp
  | ["PC","[","]","+",k] => do
    if let some n := Lexer.decimal k then return .add .pc (.lit (BitVec.ofNat 64 n))
    return .add .pc (← var e k)
  | ["if",k,"=","=","31","then","SP","[","]","else","X","[",j,"]"] =>
    do if (← num e k) = 31 then return .sp else return .x (← reg e j)
  | ["ShiftReg","(",r,",",ty,",",a,")"] => do
    guard ((← sym e ty) == "ShiftType_LSL" && (← num e a) == 0)
    return .shifted (← reg e r)
  | _ => none

private def test (e : Env) : Tokens → Option Test
  | [k] => return .fixed (← flag e k)
  | [k,"=","=",v] => return .fixed ((← sym e k) == v)
  | [k,"=","=","31","&","&","!",b] => return .fixed ((← num e k) == 31 && !(← flag e b))
  | ["ConditionHolds","(",k,")"] => do
    let (w,v) ← bits e k
    guard (w == 4)
    return .condition (BitVec.ofNat 4 v)
  | ["IsZero","(",k,")","=","=",b] => return .zero (← var e k) (← flag e b)
  | _ => none

private def arm (e : Env) (selector pattern : Tokens) : Option Bool := do
  let [k] := selector | none
  let [v] := pattern | none
  return (← sym e k) == v

private def splitAssign (ts : Tokens) : Tokens × Option Tokens :=
  let (lhs,rest) := ts.span (· != "=")
  (lhs, rest.tail?)

private def wordWidth (e : Env) : Option Nat := do
  let w ← num e "datasize"
  guard (w == 32 || w == 64)
  return w

private def atom (e : Env) (ts : Tokens) : Option Atom := do
  if let ["BranchTo","(","PC","[","]","+",offset,",",kind,")"] := ts then
    if kind != "BranchType_DIR" then guard ((← sym e kind) == "BranchType_DIR")
    return .branch (.add .pc (← var e offset))
  let (lhs,rhs) := splitAssign ts
  if let ["bits","(",w,")",k] := lhs then
    let width ← num e w
    guard (width == 4 || width == 32 || width == 64)
    if let some v := rhs then return .assign k (← expr e v) else return .clear k
  if let ["bit",k] := lhs then
    guard rhs.isNone
    return .clear k
  let some v := rhs | none
  match lhs with
  | [k] => return .assign k (← expr e v)
  | ["(",a,",",b,")"] =>
    let ["AddWithCarry","(",x,",",y,",",c,")"] := v | none
    return .sum a b (← var e x) (← var e y) (← var e c)
  | ["PSTATE.","<","N",",","Z",",","C",",","V",">"] => return .writeFlags (← expr e v)
  | ["X","[",i,"]"] => return .writeX (← reg e i) (← wordWidth e) (← expr e v)
  | ["SP","[","]"] => return .writeSP (← expr e v)
  | [k,"<",p,"+",h,":",q,">"] => do
    let hi := (← num e p) + (← num e h)
    let lo ← num e q
    guard (lo ≤ hi && hi < (← wordWidth e))
    return .assign k (.insert (.tmp k) (← expr e v) lo (hi+1-lo) (← wordWidth e))
  | _ => none

def statements (d : Decoded) : Option Offside.Code := do
  let raw ← OperationSource.raw d.file
  Offside.compile (← Lexer.bytes raw)

def specialise (e : Env) : Offside.Code → Option Cmd
  | .skip => some .skip
  | .unsupported _ => none
  | .atom ts => (atom e ts).map .atom
  | .seq p q => return .seq (← specialise e p) (← specialise e q)
  | .arm s p y n => do if ← arm e s p then specialise e y else specialise e n
  | .branch g y n => do
    match ← test e g with
    | .fixed true => specialise e y
    | .fixed false => specialise e n
    | t => return .branch t (← specialise e y) (← specialise e n)

/-- Natural interpretation of a source leaf. Conditions and case arms are
evaluated where they occur in the original statement tree. -/
noncomputable def service (j : Jump) (e : Env) : Offside.Service Frame Unit where
  condition := fun ts s => (test e ts).bind (Test.eval s)
  «matches» := fun sel pat _ => arm e sel pat
  atom := fun ts s => ((atom e ts).bind (Atom.eval j s)).map .next

theorem specialise_sound {e : Env} {p : Offside.Code} {c : Cmd}
    (checked : specialise e p = some c) (j : Jump) (s : Frame) :
    p.run (service j e) s = (c.run j s).map Offside.Exit.next := by
  induction p generalizing c s with
  | skip => cases checked; rfl
  | unsupported => simp [specialise] at checked
  | atom ts =>
    cases h : atom e ts with
    | none => simp [specialise,h] at checked
    | some a => simp [specialise,h] at checked; subst c; simp [Offside.Code.run,service,h,Cmd.run]
  | seq p q ip iq =>
    cases h : specialise e p with
    | none => simp [specialise,h] at checked
    | some a =>
      cases k : specialise e q with
      | none => simp [specialise,h,k] at checked
      | some b =>
        simp [specialise,h,k] at checked; subst c
        simp only [Offside.Code.run,ip h,Cmd.run]
        cases hs : a.run j s <;> simp [iq k]
  | arm sel pat y n iy ino =>
    cases h : arm e sel pat with
    | none => simp [specialise,h] at checked
    | some b =>
      change (do if ← arm e sel pat then _ else _) = _
      cases b <;> simp [specialise,h] at checked
      · rw [h]; exact ino checked s
      · rw [h]; exact iy checked s
  | branch g y n iy ino =>
    cases h : test e g with
    | none => simp [specialise,h] at checked
    | some t =>
      cases t with
      | fixed b =>
        change (do if ← ((test e g).bind (Test.eval s)) then _ else _) = _
        cases b <;> simp [specialise,h] at checked
        · rw [h]; exact ino checked s
        · rw [h]; exact iy checked s
      | condition cc | zero _ _ =>
        cases hy : specialise e y with
        | none => simp [specialise,h,hy] at checked
        | some a =>
          cases hn : specialise e n with
          | none => simp [specialise,h,hy,hn] at checked
          | some b =>
            simp [specialise,h,hy,hn] at checked; subst c
            change (do if ← ((test e g).bind (Test.eval s)) then _ else _) = _
            simp only [h,Option.bind_some,Cmd.run]
            generalize hk : Test.eval s _ = k
            cases k with
            | none => rfl
            | some v =>
              cases v
              · exact ino hn s
              · exact iy hy s

theorem source_iff {e : Env} {p : Offside.Code} {c : Cmd} (cert : specialise e p = some c)
    (j : Jump) (s t : Frame) :
    Offside.Evaluates (service j e) p s (.next t) ↔ c.run j s = some t := by
  rw [← Offside.run_iff, specialise_sound cert]
  cases c.run j s <;> simp

noncomputable def exec (j : Jump) (d : Decoded) (env : Env) (s : State) : Option State := do
  let body ← statements d
  let .next t ← body.run (service j env) ⟨s,fun _ => none,false⟩ | none
  return finish t

theorem exec_via_certificate {j d env s p c}
    (hp : statements d = some p) (hc : specialise env p = some c) :
    exec j d env s = (c.run j ⟨s,fun _ => none,false⟩).map finish := by
  have he := specialise_sound hc j ⟨s,fun _ => none,false⟩
  cases hk : c.run j ⟨s,fun _ => none,false⟩ <;>
    simp [exec,hp, hk] at he ⊢ <;> simp [he]

end BinaryLCM.ASL.CoreLanguage
