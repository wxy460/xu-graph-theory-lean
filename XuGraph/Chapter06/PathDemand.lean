import XuGraph.Chapter06.ResidualFork
import XuGraph.Chapter06.FlowPair

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}
variable [DecidableEq V] [Fintype V] [Fintype E]
  {P : Finset E} {t : V → ZMod 2} {f : E → ZMod 2} {g : E → ZMod 3}

variable [DecidableEq E]

omit [DecidableEq V] [Fintype E] in
theorem restrict_demand (r : Request D I U t) (s : P ⊆ I) (h : Tight D P x y)
    (keep : ∀ u ∈ U, Link D I x u → Link D (I \ P) x u) :
    Balanced D (I \ P) t := by
  intro S c
  let T := {v | if v ∈ comp D I x then x ∈ S else v ∈ S}
  have e : Closed D I T := by
    intro i m
    simp only [T,Set.mem_setOf_eq,closed_comp (D := D) (x := x) _ m]
    by_cases w : i ∈ P
    · have a : D.head i ∈ comp D I x := (h.link ⟨i,w,.inr rfl⟩).mono s
      simp [a]
    rw [c i (mem_sdiff.mpr ⟨m,w⟩)]
  rw [← r.balance T e]
  apply mass_eq
  intro v
  by_cases n : t v = 0
  · simp [n]
  by_cases l : v ∈ comp D I x
  · have p := (keep v (r.support n) l).mem c
    simp only [T,Set.mem_setOf_eq,if_pos l,p]
  simp [T,l]

omit [Fintype E] in
theorem remove_demand (r : Request D I U t) (d : Route D I U x y P) (h : Tight D P x y)
    (keep : ∀ u ∈ U, Link D I x u → Link D (I \ P) x u) :
    Request D (I \ P) (U ∪ Touched D P) (t - pulse x y 1) where
  support := by
    intro v m
    by_cases a : v ∈ U
    · exact .inl a
    have l : x ≠ v := by rintro rfl; exact a d.1
    have k : y ≠ v := by rintro rfl; exact a d.2.1
    rw [Pi.sub_apply,pulse_other l k,sub_zero] at m
    exact .inl (r.support m)
  balance := by
    intro S c
    rw [mass_sub,restrict_demand r d.2.2.2.1 h keep _ c,mass_pulse]
    simp [d.2.2.2.2.2.mem c]
  roots := r.roots.remove (fun _ m => .inr m) (fun _ m => .inl m)

omit [DecidableEq V] [Fintype E] [Fintype V] [DecidableEq E] in
theorem shift_two (a b : ZMod 3) : ∃ c, a+c ≠ 0 ∧ b-c ≠ 0 := by
  have l : ∀ a b : ZMod 3, ∃ c, a+c ≠ 0 ∧ b-c ≠ 0 := by decide
  exact l a b

omit [DecidableEq E] in
theorem adjust_pair (h : Tight D P x y) (n : x ≠ y) (g : E → ZMod 3) (U : Set V) :
    ∃ q : E → ZMod 3, Live P q ∧ ∀ v ∈ Touched D P,
      bd D (g+q) v ≠ 0 ↔ v = x ∨ v = y ∨ v ∈ U := by
  let goal v := if v ∈ Touched D P then (if v ∈ U then 1 else 0) - bd D g v else 0
  obtain ⟨p,a,r⟩ := assign_except (D := D) (I := P) (t := goal) x
    (fun v e => if_neg (mt h.link e))
  obtain ⟨b,u,w⟩ := shift_two (bd D (g+p) x) (bd D (g+p) y)
  obtain ⟨q,c,e⟩ := transfer h.1 b
  refine ⟨p+q,a.add c,fun v m => ?_⟩
  rw [← add_assoc,bd_add,e,Pi.add_apply]
  by_cases l : x = v
  · subst v
    rw [pulse_tail n]
    exact iff_of_true u (.inl rfl)
  by_cases k : y = v
  · subst v
    rw [pulse_head n,← sub_eq_add_neg]
    exact iff_of_true w (.inr (.inl rfl))
  rw [pulse_other l k,add_zero,bd_add,Pi.add_apply,r v l]
  simp [goal,m,Ne.symm l,Ne.symm k]

theorem withdraw (r : Request D I U t) (ih : Smaller D I)
    (d : Route D I U x y P) (h : Tight D P x y)
    (keep : ∀ u ∈ U, Link D I x u → Link D (I \ P) x u) : Solved D I U t := by
  have ⟨a,b,n,s,_,_⟩ := d
  obtain ⟨i,m,_⟩ := link_touch h.1 n
  obtain ⟨f,g,l⟩ := ih (remove_lt (s m) m) (remove_demand r d h keep)
  obtain ⟨p,e,z⟩ := transfer h.1 (1 : ZMod 2)
  obtain ⟨q,w,v⟩ := adjust_pair h n g U
  have c := h.1.mono s
  refine ⟨f+p,g+q,live_extend s l.two e,live_extend s l.three w,?_,?_,?_⟩
  · rw [bd_add,l.prescribed,z,sub_add_cancel]
  · intro j
    by_cases o : j ∈ Touched D P
    · rw [v _ o]
      refine ⟨fun m => active_of_two a b n c ((h.link o).mono s) ?_,fun g => .inr (.inr g.1)⟩
      rcases m with rfl|rfl|u
      · exact a
      · exact b
      exact u
    rw [bd_add,Pi.add_apply,live_bd D w o,add_zero,l.terminals]
    exact ⟨active_back o (fun _ j => ⟨x,a,y,b,n,((h.link j).mono s).symm,c⟩),keep_active o⟩
  intro j u
  by_cases k : j ∈ P
  · left
    rw [Pi.add_apply,l.two (fun y => (mem_sdiff.mp y).2 k),zero_add]
    exact h.transfer_ne e z one_ne_zero k
  rw [Pi.add_apply,Pi.add_apply,e k,w k,add_zero,add_zero]
  exact l.cover _ (mem_sdiff.mpr ⟨u,k⟩)

end DGraph.Six

end
end Xu
