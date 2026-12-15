import XuGraph.Chapter02.Computation.ByClauses
import XuGraph.Chapter01.HamiltonPorts

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}

namespace Lanes
open Xu.Decision


variable {α β : Type} {R : α → α → Prop} {S : α ⊕ β → α ⊕ β → Prop}
  {f : α → α} {d : β → α}

def insertions (f : α → α) (d : β → α) : α ⊕ β → α ⊕ β
  | .inl x => if h : ∃ c, d c = x then .inr h.choose else .inl (f x)
  | .inr c => .inl (f (d c))

theorem inserted (a : Injective d) (c : β) :
    insertions f d (.inl (d c)) = .inr c := by
  have h : ∃ b, d b = d c := ⟨c,rfl⟩
  rw [insertions,dif_pos h,a h.choose_spec]

theorem bypass (d : β → α) (x : α) :
    Follow (insertions f d) (.inl x) (.inl (f x)) := by
  by_cases h : ∃ c, d c = x
  · apply Relation.ReflTransGen.head (b := Sum.inr h.choose)
    · rw [insertions,dif_pos h]
    exact .single (by rw [insertions,h.choose_spec])
  exact .single (by rw [insertions,dif_neg h])

theorem insert_orbit (o : Orbit f) (a : Injective d) : Orbit (insertions f d) := by
  have base (x y : α) : Follow (insertions f d) (.inl x) (.inl y) := by
    induction o x y with
    | refl => exact .refl
    | @tail u v _ e ih =>
      change f u = v at e
      subst v
      exact ih.trans (bypass _ _)
  have all (x : α ⊕ β) (y : α) : Follow (insertions f d) x (.inl y) := by
    cases x with
    | inl v => exact base _ _
    | inr b => exact .head (b := Sum.inl (f (d b))) rfl (base _ _)
  rintro x (y|c)
  · exact all _ _
  exact (all x (d c)).tail (inserted a c)

theorem insert_tour [Fintype α] [Nonempty α] [Fintype β]
    (o : Orbit f) (a : Injective d) (base : ∀ x, S (.inl x) (.inl (f x)))
    (detour : ∀ c, S (.inl (d c)) (.inr c) ∧ S (.inr c) (.inl (f (d c)))) : Tour S := by
  apply Decision.Runs.tour (f := insertions f d)
  refine ⟨insert_orbit o a,?_⟩
  rintro (x|c)
  · by_cases h : ∃ c, d c = x
    · obtain ⟨b,rfl⟩ := h
      rw [inserted a]
      exact (detour _).1
    rw [insertions,dif_neg h]
    exact base x
  exact (detour c).2

theorem orbit_map (e : α ≃ β) (h : Orbit f) :
    Orbit (fun b => e (f (e.symm b))) := by
  intro a b
  obtain ⟨u,rfl⟩ := e.surjective a
  obtain ⟨v,rfl⟩ := e.surjective b
  induction h u v with
  | refl => exact .refl
  | @tail x y _ p ih =>
    exact ih.tail (by simp [p])

theorem tour_transfer [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {T : β → β → Prop} (e : α ≃ β) (l : ∀ x y, R x y ↔ T (e x) (e y)) (h : Tour R) :
    Tour T := by
  obtain ⟨f,o,s⟩ := h.runs
  apply Decision.Runs.tour
  exact ⟨orbit_map e o,fun x => by simpa using (l _ _).mp (s (e.symm x))⟩

theorem tour_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {T : β → β → Prop} (e : α ≃ β) (l : ∀ x y, R x y ↔ T (e x) (e y)) :
    Tour R ↔ Tour T :=
  ⟨tour_transfer e l,tour_transfer e.symm (by intro x y;simpa using (l (e.symm x) (e.symm y)).symm)⟩

end Lanes

end

end Xu.Complexity.Stack
