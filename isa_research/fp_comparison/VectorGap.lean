import Arm64.Trusted.ISA.Semantics

namespace IEANTN.OriginalFP
open Arm64
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def vectorFmulGap : String :=
  "unsupported AdvSIMD: simdThreeSame vector-FP FMUL (q=1 u=1 size=1 opcode=27) — vector FP not modeled in Arm64/Trusted/ISA"

/-- The fetched FFTW word sets the original model's exception, independently of both operands. -/
theorem vectorFmulException [VmMeta VmExt] (s : CpuState OsExt VmExt) :
    (decode 0x6e62dc44).map (fun op => execInstPure op s) =
      some { s with status := .Exception vectorFmulGap } := by
  have raw : decode 0x6e62dc44 = some (.simdThreeSame true true 1 2 27 2 4) := by decide +kernel
  rw [raw]
  rfl

#print axioms vectorFmulException
end IEANTN.OriginalFP
