import XuGraph.Chapter06.FlowTransfer

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}
variable [DecidableEq V] [Fintype V] [Fintype E]
  {P : Finset E} {t : V → ZMod 2} {f : E → ZMod 2} {g : E → ZMod 3}

structure Request (D : DGraph V E) (I : Finset E) (U : Set V) (t : V → ZMod 2) : Prop where
  support : ∀ ⦃x⦄, t x ≠ 0 → x ∈ U
  balance : Balanced D I t
  roots : Rooted D I U

structure Witness (D : DGraph V E) (I : Finset E) (U : Set V) (t : V → ZMod 2)
    (f : E → ZMod 2) (g : E → ZMod 3) : Prop where
  two : Live I f
  three : Live I g
  prescribed : bd D f = t
  terminals : ∀ x, bd D g x ≠ 0 ↔ Active D I U x
  cover : ∀ i ∈ I, f i ≠ 0 ∨ g i ≠ 0

def Solved (D : DGraph V E) (I : Finset E) (U : Set V) (t : V → ZMod 2) :=
  ∃ f g, Witness D I U t f g

def Smaller (D : DGraph V E) (I : Finset E) :=
  ∀ ⦃J : Finset E⦄ ⦃T : Set V⦄ ⦃t⦄, J.card < I.card → Request D J T t → Solved D J T t

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem active_of_two (a : x ∈ U) (b : y ∈ U) (n : x ≠ y) (l : Link D I x y)
    (h : Link D I x v) (w : v ∈ U) : Active D I U v := by
  by_cases e : v = x
  · exact e.symm ▸ (show Active D I U x from ⟨a,y,b,n,l⟩)
  exact ⟨w,x,a,e,h.symm⟩

omit [DecidableEq V] [Fintype E] [Fintype V] in
theorem keep_active [DecidableEq E] (n : v ∉ Touched D P) (h : Active D I U v) :
    Active D (I \ P) (U ∪ Touched D P) v := by
  obtain ⟨m,y,b,c,l⟩ := h
  let S := comp D (I \ P) v
  by_cases p : ∃ u ∈ S, u ∈ Touched D P
  · obtain ⟨u,r,w⟩ := p
    exact ⟨.inl m,u,.inr w,by rintro rfl; contradiction,r⟩
  have s : Closed D I S := by
    intro j a
    by_cases k : j ∈ P
    · exact iff_of_false (fun w => p ⟨_,w,j,k,.inl rfl⟩) (fun w => p ⟨_,w,j,k,.inr rfl⟩)
    exact closed_comp _ (mem_sdiff.mpr ⟨a,k⟩)
  exact ⟨.inl m,y,.inl b,c,l _ s mem_comp⟩

omit [DecidableEq V] [Fintype E] [Fintype V] in
theorem active_back [DecidableEq E] (n : v ∉ Touched D P)
    (pair : ∀ x ∈ Touched D P, ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ Link D I x y ∧ Link D I y z)
    (h : Active D (I \ P) (U ∪ Touched D P) v) : Active D I U v := by
  obtain ⟨m,y,b,c,l⟩ := h
  have r := m.resolve_right n
  have j := l.mono (sdiff_subset (s := I) (t := P))
  rcases b with e|e
  · exact ⟨r,y,e,c,j⟩
  obtain ⟨a,o,w,d,k,t,g⟩ := pair _ e
  exact active_of_two o d k g (j.trans t).symm r

omit [DecidableEq V] [Fintype E] [Fintype V] in
theorem remove_lt [DecidableEq E] (a : i ∈ I) (b : i ∈ P) : (I \ P).card < I.card :=
  card_lt_card ⟨sdiff_subset,fun h => (mem_sdiff.mp (h a)).2 b⟩

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem live_extend [DecidableEq E] [AddCommGroup A] {p q : E → A} (s : P ⊆ I)
    (a : Live (I \ P) p) (b : Live P q) : Live I (p+q) :=
  (a.mono sdiff_subset).add (b.mono s)

omit [Fintype V] in
theorem live_bd [AddCommGroup A] {p : E → A} (D : DGraph V E)
    (a : Live P p) (n : v ∉ Touched D P) : bd D p v = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases k : j ∈ P
  · exact pulse_other (fun h => n ⟨j,k,.inl h⟩) (fun h => n ⟨j,k,.inr h⟩)
  rw [a k,pulse_zero]
  rfl

end DGraph.Six

end
end Xu
