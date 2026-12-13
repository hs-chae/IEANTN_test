import ASL.Decode
import ASL.DecodeSource

/-! An executable reference fragment for the *static Decode/Postdecode locals*.
The source input is complete XML text content. Multi-line branches are scoped by
indentation, with a case or if taking one arm. Unsupported syntax, uninitialized
reads, an undefined instruction and fuel exhaustion all fail. The checked sites
return successfully. The helper meanings at this interface are explicit. -/
namespace BinaryLCM.ASL.Local

inductive Value
  | num (n : Nat) | bits (width value : Nat) | flag (b : Bool) | enum (id : String) | unset
  deriving Repr, DecidableEq, BEq

abbrev Env := List (String × Value)
abbrev Tokens := List String

private def tokenChars : List Char → Bool
  | [] => false
  | c::_ => c.isAlphanum || c == '_'

private def lexAux : Nat → List Char → Option Tokens
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, all@(c::cs) => do
    if c.isWhitespace then return ← lexAux fuel cs
    if tokenChars all then
      let (word, rest) := all.span fun ch => ch.isAlphanum || ch == '_'
      return String.ofList word :: (← lexAux fuel rest)
    if c == '\'' then
      let (bits, rest) := cs.span fun ch => ch == '0' || ch == '1'
      let '\'' :: rest := rest | none
      return String.ofList (['\''] ++ bits ++ ['\'']) :: (← lexAux fuel rest)
    if let d :: ds := cs then
      let op := String.ofList [c, d]
      if ["==", "!=", "<<", "&&"].contains op then return op :: (← lexAux fuel ds)
    return String.singleton c :: (← lexAux fuel cs)

/-- Split at the first matching operator outside parentheses. -/
private def cut (op : String) (xs : Tokens) : Option (Tokens × Tokens) :=
  go xs [] 0
where
  go : Tokens → Tokens → Nat → Option (Tokens × Tokens)
    | [], _, _ => none
    | s::ss, acc, depth =>
      if depth == 0 && s == op then some (acc.reverse, ss)
      else go ss (s::acc) (if s == "(" then depth+1 else if s == ")" then depth-1 else depth)

private def bits? : Value → Option (Nat × Nat)
  | .bits n v => some (n,v)
  | _ => none

private def num? : Value → Option Nat | .num x => some x | _ => none
private def flag? : Value → Option Bool | .flag x => some x | _ => none

private def decimal (s : String) : Option Nat := do
  let cs := s.toList
  guard (!cs.isEmpty)
  cs.foldlM (init := 0) fun n c => do
    guard c.isDigit
    return 10*n + (c.toNat-48)

private def atom (env : Env) (s : String) : Option Value := do
  if s == "TRUE" then return .flag true
  if s == "FALSE" then return .flag false
  if s.toList.head? == some '\'' && s.toList.getLast? == some '\'' then
    let digits := (s.toList.drop 1).dropLast
    guard (!digits.isEmpty)
    return .bits digits.length (← digits.foldlM (init := 0) fun v c =>
      if c == '0' then some (2*v) else if c == '1' then some (2*v+1) else none)
  if let some n := decimal s then return .num n
  if ["BranchType_DIRCALL","BranchType_DIR","BranchType_INDIR","BranchType_INDCALL","BranchType_RET",
      "LogicalOp_AND","LogicalOp_ORR","LogicalOp_EOR","MoveWideOp_N","MoveWideOp_Z","MoveWideOp_K",
      "AccType_NORMAL","MemOp_STORE","MemOp_PREFETCH","MemOp_LOAD"].contains s then return .enum s
  let v ← env.lookup s
  guard (v != .unset)
  return v

/-- Helper meanings exposed by this small Decode environment. No ASL Execute
body calls this evaluator. A call to HavePACExt is deliberately unsupported. -/
def call (f : String) (vs : List Value) : Option Value := do
  match f, vs with
  | "UInt", [.bits n x] =>
    guard (0 < n && x < 2^n)
    return .num x
  | "Zeros", [.num n] => return .bits n 0
  | "ZeroExtend", [.bits n x,.num k] =>
    guard (x < 2^n && n ≤ k)
    return .bits k x
  | "SignExtend", [.bits n x,.num k] =>
    guard (0 < n && x < 2^n && n ≤ k)
    return .bits k ((BitVec.ofNat n x).signExtend k).toNat
  | "DecodeShift", [.bits 2 x] =>
    return .enum (← ["ShiftType_LSL","ShiftType_LSR","ShiftType_ASR","ShiftType_ROR"][x]?)
  | "DecodeRegExtend", [.bits 3 x] =>
    return .enum (← ["ExtendType_UXTB","ExtendType_UXTH","ExtendType_UXTW","ExtendType_UXTX",
      "ExtendType_SXTB","ExtendType_SXTH","ExtendType_SXTW","ExtendType_SXTX"][x]?)
  | _, _ => none

abbrev Calls := String → List Value → Option Value

private def expr (calls : Calls) : Nat → Env → Tokens → Option Value
  | 0, _, _ => none
  | f+1, env, xs => do
    let ev := expr calls f env
    if let "if" :: rest := xs then
      let (cond, rest) ← cut "then" rest
      let (yes, no) ← cut "else" rest
      return ← ev (if ← flag? (← ev cond) then yes else no)
    if let some (a,b) := cut "&&" xs then
      if ← flag? (← ev a) then return .flag (← flag? (← ev b)) else return .flag false
    if let some (a,b) := cut "==" xs then return .flag ((← ev a) == (← ev b))
    if let some (a,b) := cut "!=" xs then return .flag ((← ev a) != (← ev b))
    if let some (a,b) := cut "<<" xs then return .num ((← num? (← ev a)) <<< (← num? (← ev b)))
    if let some (a,b) := cut ":" xs then
      let (n,x) ← bits? (← ev a)
      let (m,y) ← bits? (← ev b)
      return .bits (n+m) ((x <<< m) + y)
    match xs with
    | ["!",s] => return .flag (!(← flag? (← ev [s])))
    | [s] => atom env s
    | [s,"<",j,">"] =>
      let idx ← decimal j
      let (w,x) ← bits? (← atom env s)
      guard (idx < w)
      return .bits 1 ((x >>> idx) % 2)
    | "(" :: rest =>
      guard (rest.getLast? == some ")")
      ev rest.dropLast
    | name :: "(" :: rest =>
      guard (rest.getLast? == some ")")
      let args := rest.dropLast
      if let some (a,b) := cut "," args then calls name [← ev a, ← ev b]
      else if args.isEmpty then calls name [] else calls name [← ev args]
    | _ => none

private def evalExpr (calls : Calls) (e : Env) (xs : Tokens) := expr calls (xs.length+1) e xs

structure Line where
  indent : Nat
  tokens : Tokens
  deriving Repr, DecidableEq

private def beforeComment : List Char → List Char
  | '/' :: '/' :: _ => []
  | c :: cs => c :: beforeComment cs
  | [] => []

def lines (raw : String) : Option (List Line) := do
  let out ← (raw.toList.splitOn '\n').mapM fun s => do
    let source := beforeComment s
    let toks ← lexAux (source.length+1) source
    return Line.mk ((source.takeWhile (· == ' ')).length) toks
  return out.filter (fun l => !l.tokens.isEmpty)

private def simple (calls : Calls) (env : Env) (s : Tokens) : Option Env := do
  if s == ["UNDEFINED"] then none else
  let (lhs,rhs) := (cut "=" s).map (fun (l,r) => (l,some r)) |>.getD (s,none)
  let name ← lhs.getLast?
  let knownTypes := ["integer", "boolean", "BranchType", "MoveWideOp", "LogicalOp",
    "ShiftType", "ExtendType", "AccType", "MemOp"]
  match lhs.dropLast with
  | [] => guard ((env.lookup name).isSome)
  | ["bits","(",w,")"] =>
    guard ((num? (← atom env w)).isSome)
  | [ty] => guard (knownTypes.contains ty)
  | _ => none
  let val ← match rhs with | none => some .unset | some toks => evalExpr calls env toks
  return (name,val)::env

private def simples (calls : Calls) (env : Env) (xs : Tokens) : Option Env := do
  guard (xs.getLast? == some ";")
  (xs.dropLast.splitOn ";").foldlM (simple calls) env

private def nested (i : Nat) (xs : List Line) := xs.span (fun l => l.indent > i)

private def chooseIf (calls : Calls) (env : Env) (level : Nat) (header : Tokens)
    (body rest : List Line) : Nat → Option (List Line × List Line)
  | 0 => none
  | fuel+1 => do
    let (yes, inline) ← if header.head? == some "else" then some (true,header.drop 1) else do
      let (test, inl) ← cut "then" (header.drop 1)
      pure (← flag? (← evalExpr calls env test), inl)
    let chosen := if inline.isEmpty then body else [{indent := level+4, tokens := inline}] ++ body
    let next := rest.head?
    if yes then
      -- Drop all same-indentation elsif/else arms after this chosen branch.
      let remaining := skip level rest (rest.length+1)
      return (chosen,remaining)
    else if let some n := next then
      if n.indent == level && ["elsif","else"].contains (n.tokens.headD "") then
        let (b,r) := nested level (rest.drop 1)
        chooseIf calls env level n.tokens b r fuel
      else return ([],rest)
    else return ([],[])
where
  skip (k : Nat) (ls : List Line) : Nat → List Line
    | 0 => ls
    | f+1 =>
      match ls with
      | x::xs =>
        if x.indent == k && ["else","elsif"].contains (x.tokens.headD "") then
          skip k (nested k xs).2 f else ls
      | [] => []

private def chooseCase (env : Env) (val : Value) (arms : List Line) : Option (List Line) := do
  for arm in arms do
    match arm.tokens with
    | "when" :: label :: body =>
      if (← atom env label) == val then return [{arm with tokens := body}]
    | "otherwise" :: body => return [{arm with tokens := body}]
    | _ => none
  -- The implicit default arm of the ASL0 case statement is unreachable.
  none

structure Config where
  code : List Line
  env : Env

/-- One deterministic source-level control or assignment transition. -/
def stepWith (calls : Calls) (s : Config) : Option Config := do
  let first :: rest := s.code | none
  match first.tokens with
  | "if" :: _ =>
    let (body,tail) := nested first.indent rest
    let (chosen,tail) ← chooseIf calls s.env first.indent first.tokens body tail (rest.length+1)
    return ⟨chosen ++ tail,s.env⟩
  | "case" :: test =>
    guard (test.getLast? == some "of")
    let v ← evalExpr calls s.env test.dropLast
    let (arms,tail) := nested first.indent rest
    return ⟨(← chooseCase s.env v arms) ++ tail,s.env⟩
  | _ => return ⟨rest, ← simples calls s.env first.tokens⟩

def step := stepWith call

def run : Nat → Config → Option Env
  | _, ⟨[],env⟩ => some env
  | 0, ⟨_::_,_⟩ => none
  | k+1, s@⟨_::_,_⟩ => (step s).bind (run k)

inductive Terminates : Config → Env → Prop
  | done (e) : Terminates ⟨[],e⟩ e
  | next (move : step s = some t) (rest : Terminates t e) : Terminates s e

/-- The same source transition system with an independently defined helper provider. -/
inductive TerminatesWith (calls : Calls) : Config → Env → Prop
  | done (e) : TerminatesWith calls ⟨[],e⟩ e
  | next (move : stepWith calls s = some t) (rest : TerminatesWith calls t e) :
      TerminatesWith calls s e

theorem terminatesWith_iff (calls : Calls) (agrees : ∀ f xs, calls f xs = call f xs)
    {s e} : TerminatesWith calls s e ↔ Terminates s e := by
  have eqv : calls = call := funext (fun f => funext (agrees f))
  subst calls
  constructor
  · intro h
    induction h with
    | done => exact .done _
    | next hm _ ih => exact .next hm ih
  · intro h
    induction h with
    | done => exact .done _
    | next hm _ ih => exact .next hm ih

theorem run_sound {k s e} (h : run k s = some e) : Terminates s e := by
  induction k generalizing s with
  | zero =>
    obtain ⟨ls,env⟩ := s
    cases ls <;> simp [run] at h
    subst e; exact .done _
  | succ k ih =>
    obtain ⟨ls,env⟩ := s
    cases ls with
    | nil => simp [run] at h; subst e; exact .done _
    | cons x xs =>
      simp only [run] at h
      cases hm : step ⟨x::xs,env⟩ with
      | none => simp [hm] at h
      | some t => exact .next hm (ih (by simpa [hm] using h))

/-- Any normal derivation takes finitely many transitions and supplies sufficient fuel. -/
theorem run_complete {s e} (h : Terminates s e) : ∃ k, run k s = some e := by
  induction h with
  | done e => exact ⟨0,rfl⟩
  | @next s t e move rest ih =>
    obtain ⟨k,hk⟩ := ih
    cases s with
    | mk code env =>
      cases code with
      | nil => simp [step,stepWith] at move
      | cons l ls => exact ⟨k+1,by simp [run,move,hk]⟩

/-- All paths of the deterministic source transition end at the same normal environment. -/
theorem Terminates.unique {s e e'} (h : Terminates s e) (h' : Terminates s e') : e = e' := by
  induction h generalizing e' with
  | done e => cases h' with
              | done => rfl
              | next hm _ => simp [step,stepWith] at hm
  | next hm _ ih =>
    cases h' with
    | done => simp [step,stepWith] at hm
    | next hm' rest => cases Option.some.inj (hm.symm.trans hm'); exact ih rest

theorem Terminates.no_infinite {s e} (h : Terminates s e) :
    ¬ ∃ trace : Nat → Config, trace 0 = s ∧ ∀ i, step (trace i) = some (trace (i+1)) := by
  induction h with
  | done e =>
    rintro ⟨tr,h0,hnext⟩
    have bad := hnext 0
    simp [h0,step,stepWith] at bad
  | @next s t e hm _ ih =>
    rintro ⟨tr,h0,hnext⟩
    have h1 : tr 1 = t := Option.some.inj ((hnext 0).symm.trans (h0 ▸ hm))
    exact ih ⟨fun i => tr (i+1),h1,fun i => hnext (i+1)⟩

def initial (d : Decoded) : Option Config := do
  let page ← Tables.page d.encoding
  let env ← page.fields.mapM fun field => do
    return (field.name, Value.bits field.width (← d.get? field.name))
  let passages := LocalSource.passages d.file
  guard (!passages.isEmpty)
  let body ← passages.mapM lines
  return ⟨body.flatten,env⟩

def localsAt (i : Fin 41) : Option Env := do
  let d ← decode (loadedWord i).toNat
  let st ← initial d
  run (2*st.code.length+1) st

end BinaryLCM.ASL.Local
