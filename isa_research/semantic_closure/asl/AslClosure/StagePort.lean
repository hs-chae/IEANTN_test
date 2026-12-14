import AslClosure.StageBranch
import ASL.PlatformTranslation

namespace AslClosure.Ports.Stage
open BinaryLCM.Reference BinaryLCM.ASL.Platform

/-- Range-only identity walk for the legacy flat translation interface. Its
abstract result contains no permission decision. The byte map supplies the latter
at the separate permission step. -/
private def flatWalk : Invocation → Option (WalkResult Descriptor)
  | .walk "AArch64.TranslationTableWalk" _ true a _ _ false false n =>
      some ⟨⟨a,!(fitsPA a n),false⟩,some false⟩
  | _ => none

private def finishFlat (m : Memory) (r : Request) (p : Phase Descriptor) : Descriptor :=
  {p.descriptor with fault := p.descriptor.fault ||
      (p.permissionCheck && !(m.accessible r.mode r.address r.size))}

noncomputable def descriptor (m : Memory) (a : Address) (n : Nat) (kind : Memory.Access) : Descriptor :=
  let r : Request := ⟨a,kind,kind == .write,n⟩
  ((historicalPhase r (enable userBanks) none flatWalk).map (finishFlat m r)).getD ⟨a,true,false⟩

theorem descriptor_eq : descriptor = stage1 := by
  funext m a n kind
  unfold descriptor
  dsimp only
  rw [historical_phase]
  have enabled : (enable userBanks).el1.getLsbD 0 = true := by simp [enable]
  rw [enabled]
  cases kind <;>
    change (⟨a, !(fitsPA a n) || (true && !(m.accessible _ a n)), false⟩ : Descriptor) = _
  all_goals simp [stage1]

end AslClosure.Ports.Stage
