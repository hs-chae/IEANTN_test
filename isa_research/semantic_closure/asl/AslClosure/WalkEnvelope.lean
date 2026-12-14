import AslClosure.WalkEnvelopeSource

namespace AslClosure.Ports.Tables.Envelope
open BinaryLCM BinaryLCM.ASL Offside Reference Gate
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000

theorem bound : tested = some () := by
  simp only [tested,skeleton_parsed,initial_parsed,entry_parsed,gate_parsed,Entry.parsed,Post.parsed,nv_parsed,
    Option.bind_eq_bind,Option.bind_some]
  decide +kernel

structure Init where
  flags : Option Stage.WalkFlags.Fields := none
  normal : Bool := false

private def initSvc (record : Option Stage.WalkFlags.Fields) (a32 : Option Bool) : Service Init Unit where
  condition ts _ := if ts == ["!","secondstage"] then some true else none
  «matches» _ _ _ := none
  atom ts st := do
    match ts with
    | ["assert","!","ELUsingAArch32","(","S1TranslationRegime","(",")",")"] => guard (!(← a32)); return .next st
    | ["TLBRecord","result"] => return .next {st with flags := some (← record)}
    | ["AddressDescriptor","descaddr"] | ["bits","(","64",")","baseregister"] | ["bits","(","64",")","inputaddr"] | ["bit","nswalk"] => return .next st
    | ["descaddr.memattrs.memtype","=","MemType_Normal"] => return .next {st with normal := true}
    | _ => none

noncomputable def enter (record : Option Stage.WalkFlags.Fields) : Option Stage.WalkFlags.Fields := do
  let () ← tested
  let p ← initialBlock
  let .next out ← p.run (initSvc record Cache.regime32) {} | none
  guard out.normal
  out.flags

theorem entered (flags : Stage.WalkFlags.Fields) : enter (some flags) = some flags := by
  have first : initialBlock = some initialCode := by rfl
  rw [enter,bound,first,Cache.regime64]
  rfl

structure OutcomeOf (α : Type) where
  start : Entry.Start
  upper : Loop.State
  next : Option Loop.State
  result : α

abbrev Outcome := OutcomeOf (Sum Post.Fault Post.Record)

abbrev Return (α : Type) :=
  Entry.Start → Loop.State → Address → Memory.Access → Bool → Stage.WalkFlags.Fields → Option α

/-- The interpreter can expose the returned TLB descriptor and the record's
local fields to the stage caller. Both observers use the same source execution. -/
noncomputable def traverse (observe : Return α) (language : Loop.Language) (m : Memory) (a : Address)
    (mode : Memory.Access) (write : Bool) (initial : Option Stage.WalkFlags.Fields) : Option (OutcomeOf α) := do
  let flags ← enter initial
  let start ← Entry.startFor mode a
  let (upper,next) ← Loop.oneOrTwo language (Loop.step start (Loop.hardware m mode start) a) (Loop.initial start)
  let result ← observe start (next.getD upper) a mode write flags
  return ⟨start,upper,next,result⟩

noncomputable def execute := traverse Post.finish

theorem traversed (observe : Return α) (language : Loop.Language) (m : Memory) (a : Address) (mode : Memory.Access)
    (write : Bool) (flags : Stage.WalkFlags.Fields) (start : Entry.Start) (upper : Loop.State)
    (next : Option Loop.State) (result : α)
    (entry : Entry.startFor mode a = some start)
    (iterations : Loop.oneOrTwo language (Loop.step start (Loop.hardware m mode start) a) (Loop.initial start) =
      some (upper,next))
    (returned : observe start (next.getD upper) a mode write flags = some result) :
    traverse observe language m a mode write (some flags) = some ⟨start,upper,next,result⟩ := by
  simp only [traverse,entered,entry,iterations,returned,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem executed (language : Loop.Language) (m : Memory) (a : Address) (mode : Memory.Access)
    (write : Bool) (flags : Stage.WalkFlags.Fields) (start : Entry.Start) (upper : Loop.State)
    (next : Option Loop.State) (result : Sum Post.Fault Post.Record)
    (entry : Entry.startFor mode a = some start)
    (iterations : Loop.oneOrTwo language (Loop.step start (Loop.hardware m mode start) a) (Loop.initial start) =
      some (upper,next))
    (returned : Post.finish start (next.getD upper) a mode write flags = some result) :
    execute language m a mode write (some flags) = some ⟨start,upper,next,result⟩ :=
  traversed Post.finish language m a mode write flags start upper next result entry iterations returned

end AslClosure.Ports.Tables.Envelope
