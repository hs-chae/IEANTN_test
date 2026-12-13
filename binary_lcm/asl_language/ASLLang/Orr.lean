import ASLLang.Bindings
import ASL.CoreCache
namespace BinaryLCM.LanguageReference.Orr
open BinaryLCM.ASL BinaryLCM.Reference ACL
open CoreLanguage (body_orr_log_shift)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Locations in distinct lexical blocks. An allocated but unassigned variable
cannot be read. Assignment searches outwards; declaration allocates locally. -/
abbrev W := BitVec 64
abbrev Block := List (String × Option W)
abbrev Stack := List Block
def declare (stack : Stack) (x : String) (v : Option W) : Stack :=
  match stack with | [] => [[(x,v)]] | h :: t => ((x,v)::h) :: t

def assign : Stack → String → W → Option Stack
  | [],_,_ => none
  | h::t,x,v =>
    if (h.lookup x).isSome then some (((x,some v)::h)::t)
    else (assign t x v).map (h :: ·)

def load : Stack → String → Option W
  | [],_ => none
  | h::t,x => match h.lookup x with | some v => v | none => load t x

structure Frame where
  arch : State
  blocks : Stack

private def writer (tag op : String) : Offside.Code → Option String
  | .arm ["op"] [t] (.atom [r,"=",a,f,b]) _ => do
      guard (t == tag && f == op && a == "operand1" && b == "operand2")
      return r
  | _ => none

private def caseName (c : Offside.Code) : Option String := do
  let r ← writer "LogicalOp_AND" "AND" c
  let .arm _ _ _ b := c | none
  let q ← writer "LogicalOp_ORR" "OR" b
  let .arm _ _ _ e := b | none
  let v ← writer "LogicalOp_EOR" "EOR" e
  guard (r == q && q == v)
  return r

private def findCase : Offside.Code → List String
  | .seq a b => findCase a ++ findCase b
  | c => (caseName c).toList

/-- The three case arms infer the same type for a single name. The final X
write refers to that name. All input vectors have the checked datasize. -/
private def finalRead : Offside.Code → Option String
  | .seq _ b => finalRead b
  | .atom ["X","[","d","]","=",v] => some v
  | _ => none

def inferHoist (p : Offside.Code) : Option String := do
  let [name] := findCase p | none
  guard (!["operand1","operand2"].contains name && (← finalRead p) == name)
  return name

private def condition (env : Local.Env) (f : Frame) : ACL.Test → Option (Bool × Frame)
  | .boolean [name] => return (← Platform.flagParam env name,f)
  | .pattern [name] [value] => return ((← Platform.enumParam env name) == value,f)
  | _ => none

private def effect (env : Local.Env) (f : Frame) : Offside.Tokens → Option Frame
  | ["bits","(","datasize",")",v,"=","X","[",r,"]"] =>
    return {f with blocks := declare f.blocks v (some (f.arch.readX (← Platform.regParam env r)))}
  | ["bits","(","datasize",")",v,"=","ShiftReg","(",r,",",ty,",",n,")"] => do
    guard ((← Platform.enumParam env ty) == "ShiftType_LSL" && (← Platform.numParam env n) == 0)
    return {f with blocks := declare f.blocks v (some (f.arch.readX (← Platform.regParam env r)))}
  | [v,"=",a,op,b] => do
    let x ← load f.blocks a
    let y ← load f.blocks b
    let z ← match op with
      | "AND" => some (x &&& y) | "OR" => some (x ||| y) | "EOR" => some (x ^^^ y) | _ => none
    return {f with blocks := ← assign f.blocks v z}
  | [v,"=","NOT","(",a,")"] => do
    return {f with blocks := ← assign f.blocks v (~~~(← load f.blocks a))}
  | ["X","[",d,"]","=",v] => do
    return {f with arch := f.arch.writeX (← Platform.regParam env d) (← load f.blocks v)}
  | _ => none

def semantics (env : Local.Env) : ACL.Interface Frame Unit where
  guardValue := condition env
  leaf f ts := match effect env f ts with | some t => .continuing t | none => .error
  push f := {f with blocks := [] :: f.blocks}
  pop f := {f with blocks := f.blocks.tail}

def execute (allocate : Bool) (d : Decoded) (env : Local.Env) (s : State) : Option State := do
  let rules ← ACL.loadedRules
  let p ← CoreLanguage.statements d
  let name ← inferHoist p
  guard ((← Platform.numParam env "datasize") == 64)
  let initial := if allocate then [[(name,none)]] else [[]]
  let .continuing f := ACL.eval rules (semantics env) (ACL.lower p) ⟨s,initial⟩ | none
  return f.arch.advance

theorem inferred : inferHoist body_orr_log_shift = some "result" := by decide +kernel

theorem source (d : Decoded) (hf : d.file = "orr_log_shift.xml") :
    CoreLanguage.statements d = some body_orr_log_shift := by
  change CoreLanguage.rawBody d.file = _
  rw [hf,CoreLanguage.parse_orr_log_shift]

private theorem compiled (d : Decoded) (hf : d.file = "orr_log_shift.xml") :
    ∀ e s a, execute a d e s = (do
      guard ((← Platform.numParam e "datasize") == 64)
      let initial : Stack := if a then [[("result",none)]] else [[]]
      let .continuing f := ACL.eval ACL.standard (semantics e) (ACL.lower body_orr_log_shift)
        ⟨s,initial⟩ | none
      return f.arch.advance) := by
  intro e s a
  unfold execute
  rw [ACL.lookup_rules]
  simp [source d hf,inferred]

/-- All four callers. The source compiler is used on the reference side. The
comparison unfolds the old residual command only after its checked certificate. -/
theorem scoped_0 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (j : CoreLanguage.Jump) (s : State) :
    execute true d (Local.frozenEnv 0) s = CoreLanguage.exec j d (Local.frozenEnv 0) s := by
  rw [compiled d hf,CoreLanguage.site_0 d hf]
  simp [CoreLanguage.cmd0,CoreLanguage.Cmd.run,CoreLanguage.Atom.eval,CoreLanguage.Expr.eval,
    CoreLanguage.Frame.bind,CoreLanguage.finish,Platform.readRegister64_eq,Platform.writeRegister64_eq,
    ShiftZero.run_zero]
  rfl

theorem scoped_2 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (j : CoreLanguage.Jump) (s : State) :
    execute true d (Local.frozenEnv 2) s = CoreLanguage.exec j d (Local.frozenEnv 2) s := by
  rw [compiled d hf,CoreLanguage.site_2 d hf]
  simp [CoreLanguage.cmd2,CoreLanguage.Cmd.run,CoreLanguage.Atom.eval,CoreLanguage.Expr.eval,
    CoreLanguage.Frame.bind,CoreLanguage.finish,Platform.readRegister64_eq,Platform.writeRegister64_eq,
    ShiftZero.run_zero]
  change some (s.writeX 0 ((s.readX 31) ||| s.readX 31)).advance = _
  rw [BitVec.or_self]
  rfl

theorem scoped_5 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (j : CoreLanguage.Jump) (s : State) :
    execute true d (Local.frozenEnv 5) s = CoreLanguage.exec j d (Local.frozenEnv 5) s := by
  rw [compiled d hf,CoreLanguage.site_5 d hf]
  simp [CoreLanguage.cmd5,CoreLanguage.Cmd.run,CoreLanguage.Atom.eval,CoreLanguage.Expr.eval,
    CoreLanguage.Frame.bind,CoreLanguage.finish,Platform.readRegister64_eq,Platform.writeRegister64_eq,
    ShiftZero.run_zero]
  change some (s.writeX 0 ((s.readX 31) ||| s.readX 31)).advance = _
  rw [BitVec.or_self]
  rfl

theorem scoped_38 (d : Decoded) (hf : d.file = "orr_log_shift.xml") (j : CoreLanguage.Jump) (s : State) :
    execute true d (Local.frozenEnv 38) s = CoreLanguage.exec j d (Local.frozenEnv 38) s := by
  rw [compiled d hf,CoreLanguage.site_38 d hf]
  simp [CoreLanguage.cmd38,CoreLanguage.Cmd.run,CoreLanguage.Atom.eval,CoreLanguage.Expr.eval,
    CoreLanguage.Frame.bind,CoreLanguage.finish,Platform.readRegister64_eq,Platform.writeRegister64_eq,
    ShiftZero.run_zero]
  rfl

/-- On each official ORR word the block first writes an outer location and
the subsequent read observes it. Omitting the allocation fails on every input. -/
theorem no_hoist (d : Decoded) (hf : d.file = "orr_log_shift.xml") (s : State) :
    ∀ i ∈ [0,2,5,38], execute false d (Local.frozenEnv i) s = none := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rw [compiled d hf] <;> rfl

noncomputable def adapt (base : CoreLanguage.Jump → Decoded → Local.Env → State → Option State)
    (j : CoreLanguage.Jump) (d : Decoded) (env : Local.Env) (s : State) : Option State := by
  classical
  exact if d.file = "orr_log_shift.xml" ∧ ∃ i ∈ [0,2,5,38], env = Local.frozenEnv i then
    execute true d env s
  else base j d env s

theorem adapt_equal (base : CoreLanguage.Jump → Decoded → Local.Env → State → Option State)
    (h : base = CoreLanguage.exec) : adapt base = CoreLanguage.exec := by
  subst base
  funext j d env s
  unfold adapt
  split
  · rename_i covered
    obtain ⟨hf,i,hi,rfl⟩ := covered
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact scoped_0 _ hf _ _
    · exact scoped_2 _ hf _ _
    · exact scoped_5 _ hf _ _
    · exact scoped_38 _ hf _ _
  · rfl

end BinaryLCM.LanguageReference.Orr
