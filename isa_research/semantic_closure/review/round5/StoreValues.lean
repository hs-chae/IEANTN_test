import LCMClosure.StoreLog

namespace RoundFive.Store
open LCMClosure BinaryLCM

/-- Value-erasure holds for every starting index. The typed native history
    exported by the actual application preserves addresses and access widths. -/
theorem equal_size_logs (xs ys : List Nat) (hlen : xs.length=ys.length) (start : Nat) :
    (sequentialStores xs start).map (StoreLog.record (E:=Unit)) =
    (sequentialStores ys start).map (StoreLog.record (E:=Unit)) := by
  induction xs generalizing ys start with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have len : xs.length=ys.length := Nat.succ.inj hlen
      simpa [sequentialStores,List.zipIdx_cons,StoreLog.record] using ih ys len (start+1)

theorem actual_history (p : Arm64.CpuProgram Unit Unit) (a : Reference.State)
    (valid : Reference.ValidEntry a) (h : HOLBridge.SiteMemory.History Unit) :
    ∃ t, StoreLog.Returns (a,h)
      (t,((sequentialStores (List.replicate 454 0)).map StoreLog.record).reverse ++ h) ∧
      Reference.readback t = reference := by
  obtain ⟨t,walk,_,out⟩ := StoreLog.complete p a valid h
  refine ⟨t,?_,out⟩
  have len : reference.length=(List.replicate 454 0).length := by decide +kernel
  rw [equal_size_logs reference _ len 0] at walk
  exact walk

#print axioms actual_history
end RoundFive.Store
