import XuGraph.Chapter06.PathDemand
import XuGraph.Chapter06.RejoinBridge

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

omit [DecidableEq E] in
theorem close_remaining (d : Link D I (D.tail i) (D.head i))
    (l : ∀ v, bd D g v ≠ 0 ↔ Active D I (Touched D {i}) v) :
    ∃ b : ZMod 3, b ≠ 0 ∧ bd D g + pulse (D.tail i) (D.head i) b = 0 := by
  have at_end : ∀ v ∈ Touched D {i}, D.tail i = v ∨ D.head i = v := by
    rintro v ⟨j,h,w⟩
    obtain rfl := mem_singleton.mp h
    exact w
  by_cases n : D.tail i = D.head i
  · refine ⟨1,one_ne_zero,?_⟩
    rw [n,pulse_loop,add_zero]
    ext v
    by_contra b
    obtain ⟨a,y,e,f,_⟩ := (l v).mp b
    have j := at_end _ a
    have p := at_end _ e
    grind
  have nz := (l _).mpr (show Active D I (Touched D {i}) (D.tail i) from
    ⟨⟨i,mem_singleton_self _,.inl rfl⟩,D.head i,⟨i,mem_singleton_self _,.inr rfl⟩,n,d⟩)
  let b := -bd D g (D.tail i)
  refine ⟨b,neg_ne_zero.mpr nz,?_⟩
  let q := bd D g + pulse (D.tail i) (D.head i) b
  have off (v : V) (k : v ≠ D.head i) : q v = 0 := by
    by_cases e : D.tail i = v
    · subst v
      simp [q,pulse_tail n,b]
    have c : bd D g v = 0 := by
      by_contra a
      exact (at_end _ ((l _).mp a).1).elim e k.symm
    simp [q,pulse_other e k.symm,c]
  have m : mass q Set.univ = 0 := by
    have p : Live univ g := fun j t => (t (mem_univ j)).elim
    have h := mass_bd p (show Closed D univ Set.univ from fun _ _ => Iff.rfl)
    have t : mass (pulse (D.tail i) (D.head i) b) Set.univ = 0 := by simp [mass_pulse]
    simp only [mass,Set.mem_univ,if_true] at t h
    simp [q,mass,sum_add_distrib,h,t]
  ext v
  by_cases e : v = D.head i
  · subst v
    exact (mass_one (t := q) (Set.mem_univ (D.head i)) (fun v _ n => off v n)).symm.trans m
  exact off _ e

theorem terminal_free (m : Multiple D I) (a : i ∈ I) (ih : Smaller D I) :
    Solved D I ∅ 0 := by
  have r : Rooted D I ∅ := fun _ _ w => (m w).elim
  have req : Request D (I \ {i}) (Touched D {i}) 0 :=
    ⟨fun _ w => (w rfl).elim,fun _ _ => by simp [mass],
      r.remove (fun _ h => h) (fun _ h => h.elim)⟩
  obtain ⟨f,g,cert⟩ := ih (remove_lt a (mem_singleton_self _)) req
  have d : Link D (I \ {i}) (D.tail i) (D.head i) := by
    rw [sdiff_singleton_eq_erase]
    exact lift_link (.ends a) a (fun _ s => m s)
  obtain ⟨b,k,e⟩ := close_remaining d cert.terminals
  refine ⟨f,g+atom i b,cert.two.mono sdiff_subset,(cert.three.mono sdiff_subset).add (live_atom a),
    cert.prescribed,?_,?_⟩
  · intro v
    rw [bd_add,bd_atom,e]
    simp [Active]
  intro j v
  by_cases l : j = i
  · subst j
    rw [Pi.add_apply,cert.three (by simp),atom_self,zero_add]
    exact .inr k
  rw [Pi.add_apply,atom_ne l,add_zero]
  exact cert.cover _ (mem_sdiff.mpr ⟨v,mt mem_singleton.mp l⟩)

omit [DecidableEq E] in
theorem base (h : ∀ v, ¬Active D I U v) (r : Request D I U t) (a : Solved D I ∅ 0) :
    Solved D I U t := by
  have e : t = 0 := by
    ext v
    by_contra k
    obtain ⟨w,b,n,l⟩ := r.balance.partner k
    exact h v ⟨r.support k,w,r.support b,n,l⟩
  obtain ⟨f,g,c⟩ := a
  exact ⟨f,g,c.two,c.three,c.prescribed.trans e.symm,fun v => by
    rw [c.terminals]; exact iff_of_false (by simp [Active]) (h v),c.cover⟩

omit [DecidableEq E] in
theorem solve {I : Finset E} {U : Set V} {t : V → ZMod 2} (r : Request D I U t) :
    Solved D I U t := by
  classical
  have ih : Smaller D I := by
    intro J W s n q
    exact solve q
  by_cases m : Multiple D I
  · by_cases h : ∃ v, Active D I U v
    · obtain ⟨x,y,P,d,c,l⟩ := choose_path m h
      exact withdraw r ih d c l
    apply base (not_exists.mp h) r
    by_cases p : I.Nonempty
    · obtain ⟨i,a⟩ := p
      exact terminal_free m a ih
    exact ⟨0,0,live_zero,live_zero,bd_zero,by simp [Active],fun i w => (p ⟨i,w⟩).elim⟩
  unfold Multiple at m
  push Not at m
  obtain ⟨S,i,s⟩ := m
  exact bridge r ih s
termination_by I.card

end DGraph.Six

end
end Xu
