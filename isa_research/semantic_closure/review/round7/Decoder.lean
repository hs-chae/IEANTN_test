import Authenticated
import PhysicalObservation
namespace RoundSeven
open Arm64 FreshTransfer HOLBridge LCMClosure.TrialArithmetic
open FreshA64.Application (stop)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

abbrev Record := BitVec 64 × BitVec 64 × Bool
def correct (e : Record) := e.2.2 = decide (e.2.1.toNat ∣ e.1.toNat)

private theorem start_facts {p s f tr} (path : Auth p s f tr) (here : s.pc=0x400054#64)
    (hit : f.pc=stop.toBitVec) : RoundSix.AtTrial s (s.readReg64 (.gpr 11)).toNat (s.readReg64 (.gpr 12)).toNat := by
  cases path with
  | refl => exact (by decide : (0x400054#64)≠stop.toBitVec) (here.symm.trans hit) |>.elim
  | step i _ live image grants _ _ _ =>
    refine ⟨live,here,grants,image,?_,?_,?_⟩
    · rw [here,show (0x400054#64)=(site 21).toBitVec by rfl,fetch_bytes]
      exact (congrArg UInt32.toBitVec ((image 21).trans (words_match 21))).trans (by decide +kernel)
    · simp
    · simp

/-- Four consecutive observed PC heads expose the authentic CBZ decision. No assumption
    on the candidate, divisor, earlier trial predicate or DIT enters this local law. -/
theorem local_word {p s f tr} (path : Auth p s f tr) (here : s.pc=0x400054#64)
    (hit : f.pc=stop.toBitVec) :
    ∃ rest, tags tr = [.pc 0x400054,.div (s.readReg64 (.gpr 11)) (s.readReg64 (.gpr 12)),
                     .pc 0x400058,.pc 0x40005c,.pc (afterCB s).pc]++rest := by
  have slice := slice p s ([] : DirectBranch.History Unit) (start_facts path here hit)
  obtain ⟨t,one,h1,after1,eq1⟩ := split_site path 21 here hit
  obtain rfl := (slice.divide t).mp h1
  obtain ⟨pc₂,pc₃⟩ := next_pc s here
  obtain ⟨u,two,h2,after2,eq2⟩ := split_site after1 22 pc₂ hit
  obtain rfl := (slice.subtract u).mp h2
  obtain ⟨v,three,h3,after3,eq3⟩ := split_site after2 23 pc₃ hit
  obtain rfl := (slice.jump v).mp h3
  have dest := physical_pc s here
  change (afterCB s).pc=_ at dest
  have away : (afterCB s).pc≠stop.toBitVec := by rw [dest]; split <;> decide
  obtain ⟨rest,eq4⟩ := auth_head after3 away hit
  refine ⟨rest,?_⟩
  rw [eq1,eq2,eq3,eq4,here,pc₂,pc₃]
  rfl

def head : List Token → Option Record
  | .pc a::rest => window a rest
  | _ => none

private theorem head_sound {p s f tr} (path : Auth p s f tr) (hit : f.pc=stop.toBitVec) {e}
    (yes : e ∈ (head (tags tr)).toList) : correct e := by
  by_cases here : s.pc=0x400054#64
  · obtain ⟨rest,word⟩ := local_word path here hit
    have dest := physical_pc s here
    change (afterCB s).pc=_ at dest
    rw [word,dest] at yes
    by_cases dv : (s.readReg64 (.gpr 12)).toNat ∣ (s.readReg64 (.gpr 11)).toNat
    · rw [ite_eq_left dv] at yes
      simp [head,window] at yes
      subst e
      exact (decide_eq_true dv).symm
    · rw [ite_eq_right dv] at yes
      simp [head,window] at yes
      subst e
      exact (decide_eq_false dv).symm
  · cases path with
    | refl => simp [tags,head] at yes
    | step i _ _ _ _ fetch _ _ =>
      rw [tags,List.filterMap_append] at yes
      change e∈(head (tags _++_)).toList at yes
      rw [site_tags p _ _ i fetch,List.cons_append] at yes
      simp [head,window,here] at yes

private theorem scan_data (i : Fin 41) (s : State) (xs : List Token) :
    scan ((data i s).toList++xs)=scan xs := by fin_cases i <;> rfl

theorem scan_sound {p s f tr} (path : Auth p s f tr) (hit : f.pc=stop.toBitVec) :
    ∀ e ∈ scan (tags tr), correct e := by
  induction path with
  | refl => simp [tags,scan]
  | @step i a b f tail pc live img grants fetch edge rest ih =>
    intro e he
    have path := Auth.step i pc live img grants fetch edge rest
    have tagsHop := site_tags p a b i fetch
    rw [tags,List.filterMap_append] at he
    change e∈scan (tags _++_) at he
    rw [tagsHop,List.cons_append,scan,scan_data] at he
    rcases List.mem_append.mp he with yes | later
    · apply head_sound path hit
      rw [tags,List.filterMap_append]
      change e∈(head (tags _++_)).toList
      rw [tagsHop,List.cons_append]
      exact yes
    · exact ih hit e later

#print axioms scan_sound
end RoundSeven
