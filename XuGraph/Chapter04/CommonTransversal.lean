import XuGraph.Chapter04.RepresentativeCut

namespace Xu
open Finset
open scoped Classical

theorem Chain.injective_choice {V E A : Type*} {x y : V} {R : E → V → V → Prop}
    {L : List (Chain R x y)} (d : L.Pairwise Chain.InternallyDisjoint)
    (e : A → V) (f : Fin L.length → A)
    (w : ∀ i, e (f i) ∈ (L.get i).vertices)
    (h : ∀ a, e a ≠ x ∧ e a ≠ y) : Function.Injective f := by
  have t {i j : Fin L.length} (k : i < j) (u : f i = f j) : False := by
    have a := List.pairwise_iff_get.mp d i j k (e (f i)) (w i) (by rw [u];exact w j)
    exact a.elim (h _).1 (h _).2
  intro i j u
  rcases lt_trichotomy i j with b|b|b
  · exact (t b u).elim
  · exact b
  exact (t b u.symm).elim

namespace Representatives
open Node
variable {X : Type*} {m : ℕ} {A B : Fin m → Set X} {T : Finset X}

theorem reindex {n : ℕ} {g : Fin n → Fin m} (d : n = m) (a : Function.Injective g)
    {f : Fin n → X} (i : Function.Injective f) (t : ∀ j, f j ∈ A (g j)) :
    Transversal A (Set.range f) := by
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨a,by simp [d]⟩)
  refine ⟨f ∘ e.symm,i.comp e.symm.injective,fun j => ?_,?_⟩
  · have p : f (e.symm j) ∈ A (e (e.symm j)) := t (e.symm j)
    simpa using p
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e.symm y,rfl⟩
  rintro ⟨y,rfl⟩
  exact ⟨e y,by simp⟩

theorem read_routes (h : Chain.InnerPaths (network A B T).step start stop m) :
    ∃ C, Transversal A C ∧ Transversal B C := by
  obtain ⟨L,d,_,u,_⟩ := h
  choose a b v r using (fun i => route_choice (L.get i))
  have i := Chain.injective_choice u left a (fun j => (r j).1) (by simp)
  have j := Chain.injective_choice u right b (fun w => (r w).2.1) (by simp)
  have l := Chain.injective_choice u middle v (fun w => (r w).2.2.1) (by simp)
  have w : Function.Injective (fun q => (v q).val) := Subtype.val_injective.comp l
  exact ⟨_,reindex d i w (fun q => (r q).2.2.2.1),reindex d j w (fun q => (r q).2.2.2.2)⟩

theorem common_iff : (∃ C, Transversal A C ∧ Transversal B C) ↔ Condition A B := by
  refine ⟨fun ⟨_,p,q⟩ => necessary p q,fun t => ?_⟩
  obtain ⟨T,h⟩ := restrict_finite t
  exact read_routes (((network A B T).inner_iff (x := start) (y := stop)
    (by simp) no_shortcut m).mpr (large_separator h))

end Representatives
end Xu
