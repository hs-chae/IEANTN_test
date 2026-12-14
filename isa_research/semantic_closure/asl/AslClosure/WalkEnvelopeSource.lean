import AslClosure.WalkRepeat
import AslClosure.WalkRecord
import AslClosure.WalkGate

namespace AslClosure.Ports.Tables.Envelope
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000

open Gate (block parseBlock failed gateCode)

def initialBlock := parseBlock (block 11 33)
def nv := parseBlock (block 334 335)

/-- The offside parser handles the entire outer body in one pass. The nested
repeat has its own source parser and language-dependent termination semantics.
Its position is preserved by a single call at the original indentation. -/
def skeleton := parseBlock (block 11 335 ++ ["    RunValidatedRepeat();"] ++ Gate.rows.drop 402)
def ops (c : Code) : List Code := match c with | .seq l r => ops l ++ ops r | x => [x]
def tested : Option Unit := do
  let all := ops (← skeleton)
  let front := ops (← initialBlock)
  let (.branch ["!","secondstage"] chosen other) :: tail := all.drop front.length | none
  let .branch ["!","secondstage"] branch .skip ← Entry.firstPath | none
  let baseOps := ops (← Entry.path .base)
  let postOps := ops (← Post.path)
  let gateOps := ops (← failed)
  let oneNv := ops (← nv)
  guard (all.take front.length == front && chosen == branch && (ops other).length > 1)
  guard (tail == gateOps ++ baseOps ++ oneNv ++ [Code.atom ["RunValidatedRepeat","(",")"]] ++ postOps)
  guard (block 336 401 == WalkInputs.loopBody && Gate.rows[335]? == some "    repeat" &&
    Gate.rows[401]? == some "    until blocktranslate;" && oneNv == [Code.atom ((Lexer.lines WalkInputs.nvSetup).head!.2.dropLast)])


def initialCode := asl_checked_code% initialBlock
def entryCode := asl_checked_code% Entry.firstPath
def skeletonCode := asl_checked_code% skeleton
def nvCode := asl_checked_code% nv

theorem initial_parsed : initialBlock = some initialCode := by rfl
theorem entry_parsed : Entry.firstPath = some entryCode := by rfl
theorem gate_parsed : failed = some gateCode := by rfl
theorem skeleton_parsed : skeleton = some skeletonCode := by rfl
theorem nv_parsed : nv = some nvCode := by rfl

end AslClosure.Ports.Tables.Envelope
