import InterleavedAction

namespace HOLBridge.Physical.Interleaved
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open StructureOne (loadVec storeVec width)
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

private theorem vector (s : CpuState O Meta) (d : BitVec 5) (v : BitVec 128) :
    dm (s.writeVReg128 d v)={dm s with vectors:=fun j => if j=d then v else (dm s).vectors j} := rfl

theorem projectedLoad (sh : Shape) (z : Element) (d : BitVec 5) (a : BitVec 64) (s : CpuState O Meta) :
    dm (loaded sh z d a s)={dm s with vectors:=loadData sh z (dm s) a d} := by
  let sz := SimdMemSize.ofQ (wide sh)
  let dx := BitVec.ofNat 64 sz.bytes
  let c2 := if triple sh then s.mem.readSimdSized sz (a+dx+dx) else 0
  have chunks : (fun j : Nat => match j with
      | 0 => s.mem.readSimdSized sz a | 1 => s.mem.readSimdSized sz (a+dx) | 2 => c2 | _ => 0)=
        chunk sh a (dm s).bytes := by
    funext j
    cases j with
    | zero => cases sh <;> rfl
    | succ j => cases j with
      | zero => cases sh <;> rfl
      | succ j => cases j with
        | zero => cases sh <;> simp only [c2,sz,dx,chunk,triple,wide,↓reduceIte,BitVec.add_assoc] <;> rfl
        | succ j => rfl
  have reg (i : Nat) : simdDeinterleaveReg (wide sh) (bits z) (count sh) i (s.mem.readSimdSized sz a)
      (s.mem.readSimdSized sz (a+dx)) c2 0=
      Shuffle.mix (wide sh) (bits z) (count sh) i true (chunk sh a (dm s).bytes) :=
    (Shuffle.load ..).trans (congrArg _ chunks)
  unfold loaded loadData
  cases eqn : triple sh <;>
    simp only [sz,dx,c2,eqn,Bool.false_eq_true,↓reduceIte] at reg <;>
    simp only [Bool.false_eq_true,↓reduceIte,vector,reg]

theorem projectedStore [VmMeta Meta] (sh : Shape) (z : Element) (d : BitVec 5) (a : BitVec 64) (s : CpuState O Meta) :
    dm (saved sh z d a s)={dm s with bytes:=storeData sh z (dm s) a d} := by
  have put (mem : Mem Meta) : dm (s.setMem mem)={dm s with bytes:=mem.read8} := rfl
  unfold saved
  rw [put,StructureMany.stored]
  apply congrArg (fun (bs : BitVec 64 → BitVec 8) => ({dm s with bytes:=bs} : Arch))
  let val := fun (j : Nat) => Shuffle.mix (wide sh) (bits z) (count sh) j false
    (fun i => s.readVReg128 (d+BitVec.ofNat 5 i))
  have a0 : simdInterleaveChunk (wide sh) (bits z) (count sh) d s.readVReg128 d=val 0 :=
    Shuffle.store _ _ _ _ _ _ _ (by generalize d=i; revert i; decide +kernel)
  have a1 : simdInterleaveChunk (wide sh) (bits z) (count sh) d s.readVReg128 (d+1#5)=val 1 :=
    Shuffle.store _ _ _ _ _ _ _ (by generalize d=i; revert i; decide +kernel)
  have a2 : simdInterleaveChunk (wide sh) (bits z) (count sh) d s.readVReg128 (d+2#5)=val 2 :=
    Shuffle.store _ _ _ _ _ _ _ (by generalize d=i; revert i; decide +kernel)
  have shapes : count sh=2 ∧ triple sh=false ∨ count sh=3 ∧ triple sh=true := by cases sh <;> decide
  have twice : BitVec.ofNat 64 (2*width (wide sh))=step sh+step sh := by cases sh <;> rfl
  change _=storeData sh z (dm s) a d
  have bytes : (dm s).bytes=s.mem.read8 := rfl
  have vec : (dm s).vectors=s.readVReg128 := rfl
  unfold storeData
  simp only [regAt_eq]
  rcases shapes with ⟨k,tag⟩|⟨k,tag⟩
  · simp only [k] at a0 a1
    simp only [k,tag,Bool.false_eq_true,↓reduceIte,StructureMany.storeRegs,a0,a1]
    simpa only [val,k,bytes,vec,step] using (reverse2 (wide sh) a (val 0) (val 1) s.mem.read8).symm
  · simp only [k] at a0 a1 a2
    simp only [k,tag,↓reduceIte,StructureMany.storeRegs,BitVec.add_assoc,show 1#5+1#5=2#5 by decide,twice,a0,a1,a2]
    simpa only [val,k,bytes,vec,step] using (reverse3 (wide sh) a (val 0) (val 1) (val 2) s.mem.read8).symm

theorem projected [VmMeta Meta] (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5)
    (s : CpuState O Meta) (hist : History) : (after sh z ld n m d ⟨dm s,hist⟩).arch=dm (result sh z ld n m d s) := by
  have moved (t : CpuState O Meta) : dm t.advancePC = {dm t with pc:=(dm t).pc+4} := rfl
  unfold result
  cases h : post sh <;> cases ld <;>
    simp only [after,h,Bool.false_eq_true,↓reduceIte,moved,Writeback.write_base,projectedLoad,projectedStore]

theorem advance [VmMeta Meta] (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) (s : CpuState O Meta) :
    (result sh z ld n m d s).pc=s.pc+4 :=
  (congrArg Arch.pc (projected sh z ld n m d s [])).symm

#print axioms projected
end HOLBridge.Physical.Interleaved
