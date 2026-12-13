import ASL.Lexer

/-! Offside-rule parser and big-step semantics for the structured statement
    fragment of the 2019-12 AArch64 ASL. Nonmatching atomic syntax is an
    explicit failure in each client's primitive interpretation. -/
namespace BinaryLCM.ASL.Offside
abbrev Tokens := Lexer.Tokens
abbrev Line := Lexer.Line

inductive Exit (σ ρ : Type) where
  | next (s : σ)
  | returned (s : σ) (r : ρ)
  deriving DecidableEq, Repr

structure Service (σ ρ : Type) where
  condition : Tokens → σ → Option Bool
  «matches» : Tokens → Tokens → σ → Option Bool
  atom : Tokens → σ → Option (Exit σ ρ)

inductive Code
  | skip
  | atom (ts : Tokens)
  | seq (p q : Code)
  | branch (guard : Tokens) (yes no : Code)
  | arm (selector pattern : Tokens) (yes no : Code)
  | unsupported (ts : Tokens)
  deriving DecidableEq, Repr

def Code.run (svc : Service σ ρ) (s : σ) : Code → Option (Exit σ ρ)
  | .skip => some (.next s)
  | .atom ts => svc.atom ts s
  | .unsupported _ => none
  | .seq p q => do
    match ← p.run svc s with
    | .next t => q.run svc t
    | .returned t r => pure (.returned t r)
  | .branch g y n => do if ← svc.condition g s then y.run svc s else n.run svc s
  | .arm e pat y n => do if ← svc.matches e pat s then y.run svc s else n.run svc s

abbrev run := @Code.run

/-- Independent natural semantics, including short-circuit return, ordered
    case matching, and absence of any transition for unsupported syntax. -/
inductive Evaluates (svc : Service σ ρ) : Code → σ → Exit σ ρ → Prop
  | skip : Evaluates svc .skip s (.next s)
  | atom (h : svc.atom ts s = some out) : Evaluates svc (.atom ts) s out
  | seq (h : Evaluates svc p s (.next t)) (k : Evaluates svc q t out) :
      Evaluates svc (.seq p q) s out
  | early (h : Evaluates svc p s (.returned t r)) : Evaluates svc (.seq p q) s (.returned t r)
  | yes (h : svc.condition g s = some true) (k : Evaluates svc y s out) :
      Evaluates svc (.branch g y n) s out
  | no (h : svc.condition g s = some false) (k : Evaluates svc n s out) :
      Evaluates svc (.branch g y n) s out
  | hit (h : svc.matches e pat s = some true) (k : Evaluates svc y s out) :
      Evaluates svc (.arm e pat y n) s out
  | miss (h : svc.matches e pat s = some false) (k : Evaluates svc n s out) :
      Evaluates svc (.arm e pat y n) s out

theorem run_iff {svc : Service σ ρ} {s : σ} {out : Exit σ ρ} {p : Code} :
    p.run svc s = some out ↔ Evaluates svc p s out := by
  constructor
  · induction p generalizing s out with
    | skip => rintro ⟨⟩; exact .skip
    | atom _ => exact .atom
    | unsupported _ => simp [Code.run]
    | seq p q ih ik =>
      cases h : p.run svc s with
      | none => simp [Code.run,h]
      | some x => cases x with
        | next t => intro hq; exact .seq (ih h) (ik (by simpa [Code.run,h] using hq))
        | returned t r => simp [Code.run,h]; rintro rfl; exact .early (ih h)
    | branch g y n ih ik =>
      cases h : svc.condition g s with
      | none => simp [Code.run,h]
      | some x => cases x with
        | true => intro k; exact .yes h (ih (by simpa [Code.run,h] using k))
        | false => intro k; exact .no h (ik (by simpa [Code.run,h] using k))
    | arm e pat y n ih ik =>
      cases h : svc.matches e pat s with
      | none => simp [Code.run,h]
      | some x => cases x with
        | true => intro k; exact .hit h (ih (by simpa [Code.run,h] using k))
        | false => intro k; exact .miss h (ik (by simpa [Code.run,h] using k))
  · intro h
    induction h with
    | skip => rfl
    | atom h => exact h
    | seq _ _ hp hq => simp [Code.run,hp,hq]
    | early _ hp => simp [Code.run,hp]
    | yes h _ ih | no h _ ih | hit h _ ih | miss h _ ih => simp [Code.run,h,ih]

structure Group where
  header : Tokens
  body : List Line
  deriving Repr

private def groupsAt (indent fuel : Nat) (ls : List Line) : Option (List Group) := do
  match ls,fuel with
  | [],_ => pure []
  | _,0 => none
  | (d,h)::ls, n+1 =>
    guard (d == indent)
    let (b,r) := ls.span (fun l => l.1 > d)
    pure (⟨h,b⟩ :: (← groupsAt indent n r))

private def groups (ls : List Line) : Option (List Group) :=
  groupsAt (ls.head?.map Prod.fst |>.getD 0) ls.length ls

private def thenSplit (ts : Tokens) : Option (Tokens × Tokens) := do
  let (g,r) := ts.span (· != "then")
  let _::suffix := r | none
  guard (!g.isEmpty)
  pure (g,suffix)

private def bodyLines (inlineBody : Tokens) (block : List Line) : Option (List Line) :=
  match inlineBody,block with
  | [],[] => none
  | [],_ => some block
  | _,[] => some [(0,inlineBody)]
  | _,_ => none

private def seq (a b : Code) : Code :=
  match a,b with | .skip,b => b | a,.skip => a | a,b => .seq a b

/-- Every atom is semicolon terminated. Multiple atoms on a single line are
    executed in textual order. -/
private def atoms (ts : Tokens) : Option Code := do
  guard (ts.getLast? == some ";")
  let parts := (ts.splitOn ";").dropLast
  guard (parts.all (!·.isEmpty))
  pure (parts.foldr (fun p q => seq (.atom p) q) .skip)

private inductive Sibling
  | ordinary (p : Code)
  | ifPart (g : Tokens) (body : Code)
  | elsifPart (g : Tokens) (body : Code)
  | elsePart (body : Code)
  deriving Repr

private structure Joined where
  tailBlock : Option Code
  after : Code

private def join (xs : List Sibling) : Option Code := do
  let j ← xs.foldrM (fun x (j : Joined) => do
    match x with
    | .ordinary p =>
      guard j.tailBlock.isNone
      pure ⟨none,seq p j.after⟩
    | .ifPart g p =>
      pure ⟨none,seq (.branch g p (j.tailBlock.getD .skip)) j.after⟩
    | .elsifPart g p =>
      pure ⟨some (.branch g p (j.tailBlock.getD .skip)),j.after⟩
    | .elsePart p =>
      guard j.tailBlock.isNone
      pure ⟨some p,j.after⟩) ⟨none,.skip⟩
  guard j.tailBlock.isNone
  pure j.after

private def parseBlock : Nat → List Line → Option Code
  | 0,_ => none
  | fuel+1,ls => do
    let gs ← groups ls
    let items ← gs.mapM fun g => do
      let parseBody := fun inlineBody block =>
        (bodyLines inlineBody block).bind (parseBlock fuel)
      match g.header with
      | "if" :: rest => do
        let (c,s) ← thenSplit rest
        return Sibling.ifPart c (← parseBody s g.body)
      | "elsif" :: rest => do
        let (c,s) ← thenSplit rest
        return Sibling.elsifPart c (← parseBody s g.body)
      | "else" :: rest => return Sibling.elsePart (← parseBody rest g.body)
      | "case" :: rest => do
        guard (rest.getLast? == some "of")
        let e := rest.dropLast
        guard (!e.isEmpty)
        let arms ← groups g.body
        guard (!arms.isEmpty)
        let c ← arms.foldrM (fun a tail => do
          match a.header with
          | "when" :: label :: inlineBody =>
            return Code.arm e [label] (← parseBody inlineBody a.body) tail
          | "otherwise" :: inlineBody => do
            guard (tail == .unsupported [])
            parseBody inlineBody a.body
          | _ => none) (Code.unsupported [])
        return Sibling.ordinary c
      | ts =>
        if !g.body.isEmpty then return Sibling.ordinary (.unsupported ts)
        return Sibling.ordinary (← atoms ts)
    join items

/-- Nesting and same-line bodies consume only syntax-directed parse depth.
    Evaluation itself is structurally recursive on checked syntax, without fuel. -/
def compile (ls : List Line) : Option Code := parseBlock (2 * ls.length + 2) ls

def program (src : String) := compile (Lexer.lines src)

/-- Select one callable overload by its full declaration. The next top-level
    declaration terminates the selected body. The complete XML text is input. -/
def procedureLines (ls : List Line) (header : String) : Option Code := do
  let [(0, h)] := Lexer.lines header | none
  let hits := ls.zipIdx.filter (fun ⟨l,_⟩ => l == (0,h))
  let [(_,i)] := hits | none
  compile ((ls.drop (i+1)).takeWhile (fun l => l.1 > 0))

/-- An overload whose declaration spans multiple lines is selected by the
    complete token sequence of its declaration, including continuation lines. -/
def procedureHeader (ls header : List Line) : Option Code := do
  let first :: _ := header | none
  let hits := ls.zipIdx.filter (fun ⟨l,i⟩ => l == first && (ls.drop i).take header.length == header)
  let [(_,i)] := hits | none
  compile ((ls.drop (i + header.length)).takeWhile (fun l => l.1 > 0))

def procedure (src header : String) := procedureLines (Lexer.lines src) header

end BinaryLCM.ASL.Offside
