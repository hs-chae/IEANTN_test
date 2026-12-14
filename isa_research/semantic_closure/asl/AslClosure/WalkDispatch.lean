import AslClosure.WalkCommon
import AslClosure.WalkGate
import ASL.PlatformBranch

namespace AslClosure.Ports.Tables.Entry
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

open Lean Elab Command in
run_cmd do
  let some text := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "invalid original walker"
  let rows := text.splitOn "\n"
  let first := rows.findIdx (fun l => l.trimAscii.toString == "// First stage translation")
  let next := rows.findIdx (fun l => l.trimAscii.toString == "// Second stage translation")
  unless (rows.drop (first-1)).take (next-first) == WalkInputs.firstStage &&
      (WalkInputs.firstStage.head!).trimAscii.toString == "if !secondstage then" &&
      (rows[next-1]!).trimAscii.toString == "else" do throwError "invalid full first-stage arm"

def firstPath := Stage.Syntax.source ("Entry()" :: WalkInputs.firstStage) "Entry()"
private def program := asl_checked_code% firstPath
theorem first_parsed : firstPath = some program := by rfl

/-- Validate the complete selected control chain before any callee executes.
Higher EL and high-address arms retain their original syntax in firstPath. -/
def route : Option Unit := do
  let .branch ["!","secondstage"] first .skip ← firstPath | none
  let .seq (.atom ["inputaddr","=","ZeroExtend","(","vaddress",")"]) q := first | none
  let .seq (.atom ["el","=","AArch64.AccessUsesEL","(","acctype",")"]) q := q | none
  let .seq (.atom ["top","=","AddrTop","(","inputaddr",",","(","acctype","=","=","AccType_IFETCH",")",",","el",")"]) q := q | none
  let .seq branches geometry := q | none
  let .branch ["el","=","=","EL3"] _ r := branches | none
  let .branch ["ELIsInHost","(","el",")"] _ r := r | none
  let .branch ["el","=","=","EL2"] _ selected := r | none
  let .seq (.branch ["inputaddr","<","top",">","=","=","'0'"] lower _) common := selected | none
  guard (some lower == path .low && some common == path .common &&
    some geometry == path .grain)

theorem route_selected : route = some () := by
  rw [route,first_parsed,parsed .low,parsed .common,parsed .grain]
  rfl

def noExtensions : Features := ⟨false,false,false,false,false,false⟩

structure Start where
  low : Low
  control : Common
  layout : Geometry
  base : Base

noncomputable def startFor (mode : Memory.Access) (a : Address) (ext : Features := noExtensions) : Option Start := do
  let () ← route
  let el ← Stage.Privilege.level mode 0
  let top ← Platform.addrTop a
  guard (el != 3)
  guard (!(← Regime.host))
  guard (el != 2 && !a.getLsbD top)
  let c ← control tcr
  let low ← lowEntry c ext a root top
  let cm ← commonEntry c ext
  let g ← geometry low.large low.mid low.inputSize
  guard (Gate.baseAllowed low.found low.disabled)
  let b ← tableBase cm.ps low.ttbr Platform.Configuration.userPE.paBits low.inputSize g cm.secure
  return ⟨low,cm,g,b⟩

def startState : Start :=
  ⟨⟨25,false,false,true,false,root,Cache.expected false,false⟩,usual,⟨12,1,9,2⟩,⟨48,7,root,true,0,false,false,24⟩⟩

theorem start_selected (mode : Memory.Access) (a : Address) (ext : Features) (bound : a.toNat < 2^25) :
    startFor mode a ext = some startState := by
  have top : a.getLsbD 63 = false := Nat.testBit_lt_two_pow (lt_trans bound (by decide))
  simp only [startFor,route_selected,Stage.Privilege.current_level,Platform.addrTop_eq,Regime.guest,top,
    settings_eq,Gate.pass_gate,Option.bind_eq_bind,Option.bind_some,low_selected ext a root bound,common_selected,granule]
  have base : tableBase usual.ps root Platform.Configuration.userPE.paBits 25 ⟨12,1,9,2⟩ usual.secure =
      some ⟨48,7,root,true,0,false,false,24⟩ := first_table false
  rw [base]
  rfl

end AslClosure.Ports.Tables.Entry
