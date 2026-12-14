import AslClosure.WalkInputs
import AslClosure.CacheAttribute

namespace AslClosure.Ports.Tables.Entry
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

open Lean Elab Command WalkInputs in
run_cmd do
  let some value := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := value | throwError "missing bytes"
  for (span,part,lines) in [(shortHintsSpan,shortHintsRaw,shortHints),(walkDecodeSpan,walkDecodeRaw,walkDecode)] do
    unless raw.toUTF8.extract span.1 span.2 == part.toUTF8 &&
        Stage.Syntax.archiveCharacters part == some (String.intercalate "\n" lines) do
      throwError "walk attribute helper differs at {span.1}"

def shortPath := Stage.Syntax.source WalkInputs.shortHints
  "MemAttrHints ShortConvertAttrsHints(bits(2) RGN, AccType acctype, boolean secondstage)"
def walkAttrPath := Stage.Syntax.source WalkInputs.walkDecode
  "MemoryAttributes WalkAttrDecode(bits(2) SH, bits(2) ORGN, bits(2) IRGN, boolean secondstage)"
private def shortCode := asl_checked_code% shortPath
private def attrCode := asl_checked_code% walkAttrPath
theorem short_parsed : shortPath = some shortCode := by rfl
theorem walkattr_parsed : walkAttrPath = some attrCode := by rfl

private structure HintsFrame where
  attr : Option (BitVec 2) := none
  hint : Option (BitVec 2) := none
  transient : Option Bool := none

private def shortSvc (region : BitVec 2) (disabled : Option Bool) (symbols : List (String × BitVec 2)) :
    Service HintsFrame Cache.Hint where
  condition ts _ := match ts with
    | ["(","!","secondstage","&","&","S1CacheDisabled","(","acctype",")",")","|","|","(","secondstage","&","&",
       "S2CacheDisabled","(","acctype",")",")"] => disabled
    | _ => none
  «matches» select pat _ := do
    let ["RGN"] := select | none
    let [s] := pat | none
    let (width,value) ← Lexer.literal s
    guard (width == 2)
    return region.toNat == value
  atom ts f := do
    match ts with
    | ["MemAttrHints","result"] => return .next {}
    | ["result.attrs","=",name] => return .next {f with attr := some (← symbols.lookup name)}
    | ["result.hints","=",name] => return .next {f with hint := some (← symbols.lookup name)}
    | ["result.transient","=","FALSE"] => return .next {f with transient := some false}
    | ["return","result"] => return .returned f ⟨← f.attr,← f.hint,f.transient⟩
    | _ => none

noncomputable def short (control : Banks) (mode : Memory.Access) (region : BitVec 2) := do
  let p ← shortPath
  let .returned _ h ← p.run (shortSvc region (Cache.disabledFor control mode) (← Cache.constants)) {} | none
  return h

theorem table_hints (b : Banks) (m : Memory.Access) : short (Cache.configured b) m 1 = some ⟨3,3,some false⟩ := by
  rw [short,short_parsed,Cache.constants_bound,Cache.configured_on]
  rfl

private structure WalkFrame where
  mode : Option Memory.Access := none
  normal : Option Bool := none
  inner : Option Cache.Hint := none
  outer : Option Cache.Hint := none
  share : Option Bool := none
  outerShare : Option Bool := none
  tagged : Option Bool := none

private def attrSvc (sh outer inner : BitVec 2) (hints : Memory.Access → BitVec 2 → Option Cache.Hint) :
    Service WalkFrame Cache.Attrs where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["MemoryAttributes","memattrs"] => return .next {}
    | ["AccType","acctype","=","AccType_NORMAL"] => return .next {f with mode := some .read}
    | ["memattrs.memtype","=","MemType_Normal"] => return .next {f with normal := some true}
    | ["memattrs.inner","=","ShortConvertAttrsHints","(","IRGN",",","acctype",",","secondstage",")"] =>
      return .next {f with inner := some (← hints (← f.mode) inner)}
    | ["memattrs.outer","=","ShortConvertAttrsHints","(","ORGN",",","acctype",",","secondstage",")"] =>
      return .next {f with outer := some (← hints (← f.mode) outer)}
    | ["memattrs.shareable","=","SH","<","1",">","=","=","'1'"] => return .next {f with share := some (sh.getLsbD 1)}
    | ["memattrs.outershareable","=","SH","=","=","'10'"] => return .next {f with outerShare := some (sh == 2)}
    | ["memattrs.tagged","=","FALSE"] => return .next {f with tagged := some false}
    | ["return","MemAttrDefaults","(","memattrs",")"] =>
      return .returned f ⟨← f.normal,← f.inner,← f.outer,← f.share,← f.outerShare,← f.tagged⟩
    | _ => none

private def evalAttr (p : Code) (sh outer inner : BitVec 2) (hints : Memory.Access → BitVec 2 → Option Cache.Hint) := do
  let .returned _ a ← p.run (attrSvc sh outer inner hints) {} | none
  return a

noncomputable def walkAttrs (b : Banks) (sh outer inner : BitVec 2) : Option Cache.Attrs := do
  Cache.defaultsFor (← evalAttr (← walkAttrPath) sh outer inner (short b))

private theorem word_attr (f : Memory.Access → BitVec 2 → Option Cache.Hint) (h : Cache.Hint)
    (present : f .read 1 = some h) :
    evalAttr attrCode 0 1 1 f = some ⟨true,h,h,false,false,false⟩ := by
  have hf : f = fun a n => if a == .read && n == 1 then some h else f a n := by
    funext a n
    split
    · rename_i matched
      simp only [Bool.and_eq_true,beq_iff_eq] at matched
      obtain ⟨rfl,rfl⟩ := matched
      exact present
    · rfl
  rw [hf]
  rfl

theorem table_attrs (b : Banks) : walkAttrs (Cache.configured b) 0 1 1 = some (Cache.expected false) := by
  rw [walkAttrs,walkattr_parsed]
  simp only [Option.bind_eq_bind,Option.bind_some,word_attr _ _ (table_hints _ .read)]
  exact Cache.normal_defaults _ rfl

end AslClosure.Ports.Tables.Entry
