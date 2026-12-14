import AslClosure.WalkRoot
import AslClosure.WalkAttrs

namespace AslClosure.Ports.Tables.Entry
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

structure Control where
  t0sz : Nat
  tg0 : Nat
  epd0 : Bool
  e0pd0 : Bool
  nfd0 : Bool
  hpd0 : Bool
  ips : BitVec 3
  ha : Bool
  hd : Bool
  tbi0 : Bool
  tbi1 : Bool
  sh : BitVec 2
  inner : BitVec 2
  outer : BitVec 2
  deriving DecidableEq,Repr

def control (word : BitVec 64) : Option Control := do
  let [sz,tg,epd,e0pd,nfd,hpd,ips,ha,hd,tbi0,tbi1,sh,inner,outer] ←
    ["T0SZ","TG0","EPD0","E0PD0","NFD0","HPD0","IPS","HA","HD","TBI0","TBI1","SH0","IRGN0","ORGN0"].mapM
      (readTcr word) | none
  return ⟨sz,tg,epd == 1,e0pd == 1,nfd == 1,hpd == 1,BitVec.ofNat 3 ips,ha == 1,hd == 1,
    tbi0 == 1,tbi1 == 1,BitVec.ofNat 2 sh,BitVec.ofNat 2 inner,BitVec.ofNat 2 outer⟩

def settings : Control := ⟨39,0,false,false,false,false,5,false,false,false,false,0,1,1⟩
theorem settings_eq : control tcr = some settings := by rw [control,profile_fields]; rfl

structure Features where
  va52 : Bool
  small : Bool
  e0pd : Bool
  hpd : Bool
  af : Bool
  dbm : Bool
  deriving DecidableEq,Repr

structure Low where
  inputSize : Nat
  large : Bool
  mid : Bool
  found : Bool
  disabled : Bool
  ttbr : Address
  attrs : Cache.Attrs
  hpd : Bool

private structure Frame where
  size : Option Nat := none
  large : Option Bool := none
  mid : Option Bool := none
  maxSize : Option Nat := none
  minSize : Option Nat := none
  found : Option Bool := none
  disabled : Option Bool := none
  ttbr : Option Address := none
  attrs : Option Cache.Attrs := none
  hpd : Option Bool := none

private def lowSvc (c : Control) (ext : Features) (a ttbr : Address) (top : Nat)
    (attrs : BitVec 2 → BitVec 2 → BitVec 2 → Option Cache.Attrs) : Service Frame Unit where
  condition ts f := match ts with
    | ["inputsize","<","inputsize_min"] => do return decide ((← f.size) < (← f.minSize))
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["inputsize","=","64","-","UInt","(","TCR_EL1.T0SZ",")"] => return .next {f with size := some (64-c.t0sz)}
    | ["largegrain","=","TCR_EL1.TG0","=","=","'01'"] => return .next {f with large := some (c.tg0 == 1)}
    | ["midgrain","=","TCR_EL1.TG0","=","=","'10'"] => return .next {f with mid := some (c.tg0 == 2)}
    | ["inputsize_max","=","if","Have52BitVAExt","(",")","&","&","largegrain","then","52","else","48"] =>
      return .next {f with maxSize := some (if ext.va52 && (← f.large) then 52 else 48)}
    | ["inputsize_min","=","64","-","(","if","!","HaveSmallPageTblExt","(",")","then","39","else","if","largegrain",
       "then","47","else","48",")"] =>
      let large ← f.large
      return .next {f with minSize := some (64 - (if !ext.small then 39 else if large then 47 else 48))}
    | ["basefound","=","inputsize",">","=","inputsize_min","&","&","inputsize","<","=","inputsize_max","&","&",
       "IsZero","(","inputaddr","<","top",":","inputsize",">",")"] =>
      let n ← f.size
      return .next {f with found := some ((← f.minSize) ≤ n && n ≤ (← f.maxSize) &&
        a.toNat / 2^n % 2^(top+1-n) == 0)}
    | ["disabled","=","TCR_EL1.EPD0","=","=","'1'","|","|","(","PSTATE.EL","=","=","EL0","&","&",
       "HaveE0PDExt","(",")","&","&","TCR_EL1.E0PD0","=","=","'1'",")"] =>
      return .next {f with disabled := some (c.epd0 || (ext.e0pd && c.e0pd0))}
    | ["disabled","=","disabled","|","|","(","el","=","=","EL0","&","&","acctype","=","=","AccType_NONFAULT",
       "&","&","TCR_EL1.NFD0","=","=","'1'",")"] =>
      return .next {f with disabled := some (← f.disabled)}
    | ["baseregister","=","TTBR0_EL1"] => return .next {f with ttbr := some ttbr}
    | ["descaddr.memattrs","=","WalkAttrDecode","(","TCR_EL1.SH0",",","TCR_EL1.ORGN0",",","TCR_EL1.IRGN0",",","secondstage",")"] =>
      return .next {f with attrs := some (← attrs c.sh c.outer c.inner)}
    | ["hierattrsdisabled","=","AArch64.HaveHPDExt","(",")","&","&","TCR_EL1.HPD0","=","=","'1'"] =>
      return .next {f with hpd := some (ext.hpd && c.hpd0)}
    | _ => none

private def lowEval (p : Code) (c : Control) (ext : Features) (a ttbr : Address) (top : Nat)
    (attrs : BitVec 2 → BitVec 2 → BitVec 2 → Option Cache.Attrs) : Option Low := do
  let .next f ← p.run (lowSvc c ext a ttbr top attrs) {} | none
  return ⟨← f.size,← f.large,← f.mid,← f.found,← f.disabled,← f.ttbr,← f.attrs,← f.hpd⟩

noncomputable def lowEntry (c : Control) (ext : Features) (a ttbr : Address) (top : Nat) := do
  lowEval (← path .low) c ext a ttbr top (walkAttrs Cache.pe)

private theorem low_profile (ext : Features) (a ttbr : Address)
    (attrs : BitVec 2 → BitVec 2 → BitVec 2 → Option Cache.Attrs) (result : Cache.Attrs)
    (h : attrs 0 1 1 = some result) :
    lowEval (code .low) settings ext a ttbr 63 attrs =
    some ⟨25,false,false,a.toNat / 2^25 % 2^39 == 0,false,ttbr,result,false⟩ := by
  have f : attrs = fun sh o i => if sh == 0 && o == 1 && i == 1 then some result else attrs sh o i := by
    funext sh o i
    split
    · rename_i matched
      simp only [Bool.and_eq_true,beq_iff_eq] at matched
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := matched
      exact h
    · rfl
  rw [f]
  obtain ⟨va,small,e0pd,hpd,af,dbm⟩ := ext
  cases va <;> cases small <;> cases e0pd <;> cases hpd <;> rfl

theorem low_selected (ext : Features) (a ttbr : Address) (bound : a.toNat < 2^25) :
    lowEntry settings ext a ttbr 63 = some ⟨25,false,false,true,false,ttbr,Cache.expected false,false⟩ := by
  rw [lowEntry,parsed]
  change lowEval (code .low) settings ext a ttbr 63 (walkAttrs Cache.pe) = _
  have h : walkAttrs Cache.pe 0 1 1 = some (Cache.expected false) := table_attrs _
  rw [low_profile ext a ttbr (walkAttrs Cache.pe) _ h,Nat.div_eq_of_lt bound]
  rfl

end AslClosure.Ports.Tables.Entry
