/- Actual unpaired L300 C++ entry; only the consumed contribution differs.
Old programs, all768 point inputs and both unused low fields are preserved. -/
import SynergyMomentCHi.Bindings
namespace SynergyVectorC300
open ScopedC ScopedC.Syntax ScopedC.Machine ScopedNumerical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 100000

def contribution : Expr := .call (.var "divI")
  [.call (.var "mul") [SynergyMomentC.massTerm,.call (.var "rat") [.nat 300,.nat 1]],
   .call (.var "positiveSub") [.call (.var "rat") [.nat 300,.nat 1],.var "fd"]]
def accumulation : Stmt := .eval (.binary "=" (.var "total")
  (.call (.var "add") [.var "total",contribution]))
def loopStatements : List Stmt :=
  (SynergyMomentCHi.loopStatements .mass).take 8 ++ [accumulation] ++
    (SynergyMomentCHi.loopStatements .mass).drop 9

def entry : Function :=
  {SynergyHeightC.Generated.f_main with name:="__wrap_main",body:=.sequence (
    SynergyHeightC.PointExecuteAPI.mainStatements.take 6 ++
    [.whileLoop (.binary "<" (.var "i") (.var "cells")) (.sequence loopStatements)] ++
    SynergyHeightC.PointExecuteAPI.mainStatements.drop 7)}
def code : List Function := SynergyHeightC.Bundle.code ++ [entry]
def actualSource : String := include_str "../../source/unpaired300-entry.cpp"
def actualUnit : String := include_str "../../source/unpaired300.cpp"

theorem actual_source : SynergyMomentC.renderCLinkageFunction entry=some actualSource := by
  decide +kernel

theorem actual_unit : actualUnit=
    "#include \"../../moment-program-v1/source/base/height_bundle.cpp\"\n"++actualSource := rfl

theorem entry_symbol : entry.name="__wrap_main" := rfl

theorem original_code_included (f : Function) (old : f ∈ SynergyHeightC.Bundle.code) :
    f ∈ code := List.mem_append_left _ old

abbrev patched := SynergyMomentCHi.patched

theorem low_preserved (c : ProofBox) : (patched c).lo=c.lo := rfl

theorem high_same (c : ProofBox) :
    (patched c).hi=(SynergyHeightC.MainWeightModel.adjustedC c).hi := rfl

theorem fc_same (c : ProofBox) : (⟨(patched c).hi,(patched c).hi⟩ : ProofBox)=
    SynergyHeightC.MainWeightModel.fc c := rfl

theorem literal_shift : (ProofBox.literal 128 21600 1).hi=21600*ProofBox.scale 128 :=
  SynergyMomentCHi.literal_shift

theorem high_integer_exact (c : ProofBox) : (patched c).hi=c.hi+21600*ProofBox.scale 128 :=
  SynergyMomentCHi.high_integer_exact c

theorem old_execution_preserved {rank : Nat} {name : String} {args : List Value}
    {s t : State} {v : Value}
    (old : ArraySourceCalls.SourceCall SynergyC.Header.layout SynergyHeightC.Bundle.code
      rank name args s v t) :
    ArraySourceCalls.SourceCall SynergyC.Header.layout code rank name args s v t :=
  ArraySourceCalls.code_extension original_code_included old

#print axioms actual_source
#print axioms actual_unit
#print axioms entry_symbol
#print axioms original_code_included
#print axioms low_preserved
#print axioms high_same
#print axioms fc_same
#print axioms literal_shift
#print axioms high_integer_exact
#print axioms old_execution_preserved
end SynergyVectorC300
