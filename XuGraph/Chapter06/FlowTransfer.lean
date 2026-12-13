import XuGraph.Chapter06.FlowBoundary

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}

variable [AddCommGroup A] [DecidableEq V] [Fintype E]
  {p q : E → A} {t r : V → A} {b : A}

theorem transfer (l : Link D I x y) (b : A) :
    ∃ p : E → A, Live I p ∧ bd D p = pulse x y b := by
  classical
  let S := {v | ∃ p : E → A, Live I p ∧ bd D p = pulse x v b}
  have a : x ∈ S := ⟨0,live_zero,by rw [bd_zero,pulse_loop]⟩
  refine l S ?_ a
  intro i m
  constructor
  · rintro ⟨p,h,e⟩
    refine ⟨p + atom i b,h.add (live_atom m),?_⟩
    rw [bd_add,bd_atom,e]
    ext v
    simp only [Pi.add_apply,pulse]
    abel
  rintro ⟨p,h,e⟩
  refine ⟨p - atom i b,h.sub (live_atom m),?_⟩
  rw [bd_sub,bd_atom,e]
  ext v
  simp only [Pi.sub_apply,pulse]
  abel

variable [Fintype V]

def Balanced (D : DGraph V E) (I : Finset E) (t : V → A) :=
  ∀ S, Closed D I S → mass t S = 0

omit [DecidableEq V] [Fintype E] in
theorem Balanced.partner (h : Balanced D I t) (w : t x ≠ 0) :
    ∃ y, t y ≠ 0 ∧ x ≠ y ∧ Link D I x y := by
  by_contra! a
  apply w
  rw [← mass_one (t := t) (S := comp D I x) mem_comp,h _ closed_comp]
  intro v m n
  by_contra b
  exact a v b n.symm m

theorem Balanced.solve {t : V → A} (h : Balanced D I t) :
    ∃ p, Live I p ∧ bd D p = t := by
  classical
  by_cases m : t = 0
  · exact ⟨0,live_zero,by rw [bd_zero,m]⟩
  have := Function.ne_iff.mp m
  obtain ⟨x,w⟩ := this
  obtain ⟨y,wy,n,l⟩ := h.partner w
  obtain ⟨q,a,g⟩ := transfer l (t x)
  have h' : Balanced D I (t - bd D q) :=
    fun S c => by rw [mass_sub,h _ c,mass_bd a c,sub_zero]
  obtain ⟨p,r,d⟩ := h'.solve
  exact ⟨p+q,r.add a,by rw [bd_add,d,sub_add_cancel]⟩
termination_by (univ.filter fun v => t v ≠ 0).card
decreasing_by
  apply card_lt_card
  refine ⟨fun z u => ?_,fun i => ?_⟩
  · rw [mem_filter] at u ⊢
    refine ⟨u.1,fun v => u.2 ?_⟩
    have k : x ≠ z := by rintro rfl; exact w v
    have j : y ≠ z := by rintro rfl; exact wy v
    rw [Pi.sub_apply,g,pulse_other k j,v,sub_zero]
  have vx := (mem_filter.mp (i (mem_filter.mpr ⟨mem_univ x,w⟩))).2
  rw [Pi.sub_apply,g,pulse_tail n,sub_self] at vx
  contradiction

theorem assign_except (x : V) (h : ∀ v, ¬ Link D I x v → t v = 0) :
    ∃ p, Live I p ∧ ∀ v, x ≠ v → bd D p v = t v := by
  let r := fun v => t v - if x = v then mass t Set.univ else 0
  have hr : Balanced D I r := by
    intro S c
    have e : mass r S = mass t S - (if x ∈ S then mass t Set.univ else 0) := by
      let f v := if x = v then mass t Set.univ else 0
      change mass (t-f) S = _
      rw [mass_sub]
      congr 1
      unfold mass
      rw [sum_eq_single x]
      · simp [f,mass]
      · intro v _ n
        simp [f,n.symm]
      simp
    rw [e, sub_eq_zero]
    split
    · apply mass_eq
      intro v
      by_cases g : v ∈ S
      · simp [g]
      simp [g,h _ fun l => g (l _ c ‹x ∈ S›)]
    unfold mass
    apply sum_eq_zero
    intro v _
    split
    · exact h _ (fun l => ‹x ∉ S› (l.symm _ c ‹_›))
    rfl
  obtain ⟨p,a,e⟩ := hr.solve
  exact ⟨p,a,fun v n => by simp [e,r,n]⟩

theorem link_of_transfer (s : Live I p) (t : bd D p = pulse x y b) (n : b ≠ 0) :
    Link D I x y := by
  intro S c m
  have e := mass_bd s c
  by_contra r
  rw [t,mass_pulse,if_pos m,if_neg r,sub_zero] at e
  exact n e

end DGraph.Six

end
end Xu
