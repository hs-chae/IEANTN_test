import Grammar

namespace RoundSeven
open Arm64 FreshTransfer LCMClosure HOLBridge
open FreshA64.Application (stop)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

/-- A path of the original instruction relation through the specified image. It imposes
    no trial-loop predicate, fixed register values, primality, or arithmetic checks. -/
inductive Auth (p : Program) : State → State → List Effect → Prop where
  | refl (s : State) : Auth p s s []
  | step (i : Fin 41) {s t f tr} (pc : s.pc=(site i).toBitVec) (running : s.status=.Running)
      (image : FreshA64.Application.CodeLoaded (project s).mem) (map : Grants s.mem)
      (fetch : p.fetchMem s.mem s.pc=some (dmInstr i)) (edge : Step p s t)
      (tail : Auth p t f tr) : Auth p s f (stepEffects p s t ++ tr)

theorem auth_prefix (p : Program) {a b : FreshA64.State} (path : FreshA64.Application.Path a b)
    (loaded : FreshA64.Application.CodeLoaded a.mem) (s : State) (rel : project s=a)
    (run : s.status=.Running) (grants : Grants s.mem) :
    ∃ t tr, Auth p s t tr ∧ project t=b := by
  induction path generalizing s with
  | refl a => exact ⟨s,[],.refl _,rel⟩
  | cons live _ checked _ ih =>
    subst_vars
    obtain ⟨j,h⟩ := checked_edge _ _ loaded (checked tight tight_OK)
    have pc : s.pc=(site j).toBitVec := congrArg UInt64.toBitVec h.pc
    have hf := fetch_for_site p s j (pc ▸ aligned j) (pc ▸ grants.code j) h.image
    have ok : StoreOK j s := by
      intro atStore
      obtain ⟨k,addr⟩ := h.store atStore
      have equ : FreshA64.Application.slot k.val=FreshTransfer.slot k := by
        simp only [FreshA64.Application.slot,FreshTransfer.slot,Nat.toUInt64,UInt64.ofNat_add]; rfl
      have e := congrArg UInt64.toBitVec (addr.trans equ)
      change s.regs.read 4 + (s.regs.read 0 <<< 3) = (FreshTransfer.slot k).toBitVec at e
      rw [e]; exact grants.output k
    obtain ⟨corr,frame,perm⟩ := agree_at j s ok
    let next := execInstPure (dmInstr j) s
    have edge : Step p s next := .exec run hf (FreshTransfer.decodes j).2.2
    obtain ⟨t,tr,rest,eq⟩ := ih h.loaded next (corr.trans h.exec)
      ((congrArg Prod.fst frame).trans run) (grants.transport perm)
    exact ⟨t,_,.step j pc run loaded grants hf edge rest,eq⟩

theorem off_stop (i : Fin 41) : (site i).toBitVec ≠ stop.toBitVec := by revert i; decide +kernel

theorem first_of_auth {p s f tr} (path : Auth p s f tr) (hit : f.pc=stop.toBitVec) :
    RoundSix.First p s f tr := by
  induction path with
  | refl => exact .here _ hit
  | step i pc _ _ _ _ edge _ ih =>
    exact .next (fun e => off_stop i (pc.symm.trans e)) edge (ih hit)

theorem authenticated_first (p : Program) (s : State) (entry : FreshA64.Application.Entry (project s))
    (running : s.status=.Running) (grants : Grants s.mem) {f tr} (walk : RoundSix.First p s f tr) :
    Auth p s f tr := by
  obtain ⟨g,r⟩ := FreshA64.Application.machine_returns (project s) entry
  obtain ⟨t,trace,auth,h⟩ := auth_prefix p r.path entry.2.1 s rfl running grants
  have hit : t.pc=stop.toBitVec := congrArg UInt64.toBitVec ((congrArg FreshA64.State.pc h).trans r.pc)
  obtain ⟨_,_,_,_,unique⟩ := RoundSix.canonical p s entry running grants
  obtain ⟨ft,es⟩ := unique _ _ walk
  obtain ⟨endEq,trEq⟩ := unique _ _ (first_of_auth auth hit)
  exact (endEq.trans ft.symm) ▸ (trEq.trans es.symm) ▸ auth

private theorem site_unique (i j : Fin 41) : (site i).toBitVec=(site j).toBitVec → i=j := by
  revert i j; decide +kernel

theorem split_site {p s f tr} (path : Auth p s f tr) (i : Fin 41) (loc : s.pc=(site i).toBitVec)
    (hit : f.pc=stop.toBitVec) :
    ∃ t tail, Step p s t ∧ Auth p t f tail ∧ tags tr=.pc s.pc :: ((data i s).toList++tags tail) := by
  cases path with
  | refl => exact (off_stop i (loc.symm.trans hit)).elim
  | step j pc _ _ _ fetch edge tail =>
    obtain rfl := site_unique j i (pc.symm.trans loc)
    exact ⟨_,_,edge,tail,by rw [tags,List.filterMap_append]; change tags _++_=_; rw [site_tags p _ _ j fetch]; rfl⟩

theorem auth_head {p s f tr} (path : Auth p s f tr) (no : s.pc≠stop.toBitVec) (hit : f.pc=stop.toBitVec) :
    ∃ xs, tags tr=.pc s.pc::xs := by
  cases path with
  | refl => exact (no hit).elim
  | step i _ _ _ _ fetch _ _ =>
    rw [tags,List.filterMap_append]
    change ∃ xs, tags _++_=_
    rw [site_tags p _ _ i fetch,List.cons_append]
    exact ⟨_,rfl⟩

end RoundSeven
