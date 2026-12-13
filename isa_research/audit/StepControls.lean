import ISAIndependent.Checked
open FreshA64
namespace ISAExperiment

def atWord (w : UInt32) : ByteMem := fun a =>
  if a.toNat < 4 then (w >>> (8*a.toNat).toUInt32).toUInt8 else 0xa5

def registers (i : Nat) : UInt64 :=
  if i == 4 then 0x420008 else if i == 11 then 0x1122334455667788 else 0

def feed (w : UInt32) :=
  stepIn ⟨fun _ => true, fun _ => true, fun _ => true, true⟩
    ⟨0,registers,0,⟨false,false,false,false⟩,atWord w,fun _ => 0⟩

theorem equalityHasNoBorrow : (feed 0xeb01001f).map (fun s => s.flags.c) = some true := by decide +kernel
theorem lowByteFirst : (feed 0xf820788b).map (fun s => s.mem 0x420008) = some 0x88 := by decide +kernel
theorem zeroDivisor : (feed 0x9ac00800).map (fun s => s.regs 0) = some 0 := by decide +kernel
end ISAExperiment
