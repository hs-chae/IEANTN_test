import DeepMindProbe
namespace ISACampaign.DM
open Arm64

def fetched (word : BitVec 32) (split : Bool := true) (seed : Nat := 0) : Option (CpuState Unit Unit) :=
  let s := start 0x400000 seed word split
  let p : CpuProgram Unit Unit := {}
  (p.fetchMem s.mem s.pc).map (fun i => execInstPure i s)

theorem duplicateLoadRejected : decode 0xa9407c1f = none := by decide +kernel
theorem distinctLoadAccepted : (decode 0xa940041f).isSome = true := by decide +kernel
theorem carryInputOrder :
    (fetched 0xeb01001f).map (fun s => s.pstate.c) = some false ∧
    (fetched 0xeb00003f).map (fun s => s.pstate.c) = some true := by decide +kernel
theorem wordClearsHighHalf :
    (fetched 0x2a0103e0 true 1).map (fun s => s.readReg64 Reg.x0) = some 0xfffffffe ∧
    (fetched 0xaa0103e0 true 1).map (fun s => s.readReg64 Reg.x0) = some 0xfffffffffffffffe := by decide +kernel
theorem storePermissions :
    (fetched 0xf820788b false).map (·.status) = some (.Exception "permission fault") ∧
    (fetched 0xf820788b true).map (·.status) = some .Running ∧
    (fetched 0xf820788b true).map (fun s => s.mem.read8 13) = some 12 ∧
    (fetched 0xf820788b false).map (fun s => s.mem.read8 13) = some 0xa5 := by decide +kernel
theorem missingDivisionContradicted : (decode 0x9ac2096b).isSome = true := by decide +kernel
theorem zeroAndUdfDiffer : decode 0 = none ∧ decode 1 = some (.udf 1) := by decide +kernel

end ISACampaign.DM
