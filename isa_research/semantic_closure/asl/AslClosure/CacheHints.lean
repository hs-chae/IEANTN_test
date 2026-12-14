import AslClosure.CacheRegisters

namespace AslClosure.Ports.Cache
open BinaryLCM.ASL Offside BinaryLCM.Reference
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

structure Hint where
  attrs : BitVec 2
  hints : BitVec 2
  transient : Option Bool
  deriving DecidableEq

private structure Locals where
  attrs : Option (BitVec 2) := none
  hints : Option (BitVec 2) := none
  transient : Option Bool := none

private def hintsSvc (symbols : List (String × BitVec 2)) (n : BitVec 4) (disabled : Option Bool) : Service Locals Hint where
  condition ts _ := do
    match ts with
    | ["S1CacheDisabled","(","acctype",")"] => disabled
    | ["attrfield","<","3",":","2",">","=","=","'00'"] => return n.extractLsb' 2 2 == 0
    | ["attrfield","<","3",":","0",">","=","=","'0100'"] => return n == 4
    | ["attrfield","<","3",":","2",">","=","=","'01'"] => return n.extractLsb' 2 2 == 1
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["assert","!","IsZero","(","attrfield",")"] => guard (n != 0); return .next f
    | ["MemAttrHints","result"] => return .next {}
    | ["result.attrs","=","MemAttr_NC"] => return .next {f with attrs := some (← symbols.lookup "MemAttr_NC")}
    | ["result.attrs","=","MemAttr_WT"] => return .next {f with attrs := some (← symbols.lookup "MemAttr_WT")}
    | ["result.attrs","=","MemAttr_WB"] => return .next {f with attrs := some (← symbols.lookup "MemAttr_WB")}
    | ["result.attrs","=","attrfield","<","3",":","2",">"] => return .next {f with attrs := some (n.extractLsb' 2 2)}
    | ["result.hints","=","MemHint_No"] => return .next {f with hints := some (← symbols.lookup "MemHint_No")}
    | ["result.hints","=","attrfield","<","1",":","0",">"] => return .next {f with hints := some (n.extractLsb' 0 2)}
    | ["result.transient","=","TRUE"] => return .next {f with transient := some true}
    | ["result.transient","=","FALSE"] => return .next {f with transient := some false}
    | ["return","result"] => return .returned f ⟨← f.attrs,← f.hints,f.transient⟩
    | _ => none

private def evalHints (p : Code) (symbols : List (String × BitVec 2)) (n : BitVec 4) (disabled : Option Bool) : Option Hint := do
  let .returned _ x ← p.run (hintsSvc symbols n disabled) {} | none
  return x

noncomputable def hintsFor (b : Banks) (m : Memory.Access) (n : BitVec 4) := do
  evalHints (← path .hints) (← constants) n (disabledFor b m)

def fullHint (disabled : Bool) : Hint :=
  if disabled then ⟨0,0,none⟩ else ⟨3,3,some false⟩

theorem full_hints (b : Banks) (m : Memory.Access) : hintsFor b m 15 =
    some (fullHint (!(if m == .fetch then b.el1.getLsbD 12 else b.el1.getLsbD 2))) := by
  rw [hintsFor,parsed,constants_bound,disabled_for]
  cases !(if m == .fetch then b.el1.getLsbD 12 else b.el1.getLsbD 2) <;> rfl

structure Attrs where
  normal : Bool
  inner : Hint
  outer : Hint
  shareable : Bool
  outerShareable : Bool
  tagged : Bool
  deriving DecidableEq

private def defaultsSvc (bothNC : Bool) : Service Attrs Attrs where
  condition ts f := match ts with
    | ["memattrs.memtype","=","=","MemType_Device"] => some (!f.normal)
    | ["memattrs.inner.attrs","=","=","MemAttr_NC","&","&","memattrs.outer.attrs","=","=","MemAttr_NC"] =>
        some bothNC
    | _ => none
  «matches» _ _ _ := none
  atom ts f := match ts with
    | ["memattrs.device","=","DeviceType","UNKNOWN"] => some (.next f)
    | ["memattrs.shareable","=","TRUE"] => some (.next {f with shareable := true})
    | ["memattrs.outershareable","=","TRUE"] => some (.next {f with outerShareable := true})
    | ["return","memattrs"] => some (.returned f f)
    | _ => none

def defaultsFor (f : Attrs) : Option Attrs := do
  let p ← path .defaults
  let nc ← (← constants).lookup "MemAttr_NC"
  let .returned _ result ← p.run (defaultsSvc ((f.inner.attrs == nc) && (f.outer.attrs == nc))) f | none
  return result

def normalDefaults (f : Attrs) : Attrs :=
  if (f.inner.attrs == 0) && (f.outer.attrs == 0) then {f with shareable := true,outerShareable := true} else f

theorem normal_defaults (f : Attrs) (normal : f.normal = true) : defaultsFor f = some (normalDefaults f) := by
  rw [defaultsFor,parsed,constants_bound]
  obtain ⟨n,i,o,s,t,g⟩ := f
  cases normal
  change (do
    let .returned _ v ← (code .defaults).run (defaultsSvc ((i.attrs == 0) && (o.attrs == 0))) ⟨true,i,o,s,t,g⟩ | none
    return v) = _
  unfold normalDefaults
  generalize ((i.attrs == 0) && (o.attrs == 0)) = nc
  cases nc <;> rfl

end AslClosure.Ports.Cache
