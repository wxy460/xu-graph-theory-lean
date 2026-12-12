import XuGraph.Chapter01.Kings

namespace Xu
namespace Kings
variable {V W : Type*} {R : V → V → Prop}

def Royal (R : V → V → Prop) :=
  (∀ x y, R x y ↔ x ≠ y ∧ ¬ R y x) ∧
  (∀ x y, x = y ∨ R x y ∨ ∃ z, R x z ∧ R z y)

def graph (v : Nonempty V) (R : V → V → Prop) : DGraph V {p : V × V // R p.1 p.2} :=
  ⟨v,Subtype.val⟩

theorem realizes (v : Nonempty V) (h : Royal R) :
    (graph v R).Tournament ∧ ∀ x, (graph v R).King x := by
  let D := graph v R
  have arc (x y : V) : D.Arc x y ↔ R x y := by
    refine ⟨?_,fun a => ⟨⟨(x,y),a⟩,rfl⟩⟩
    rintro ⟨⟨⟨i,j⟩,p⟩,e⟩
    change (i,j) = (x,y) at e
    cases e
    exact p
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun e => (h.1 _ _ |>.mp e.property).1
  · intro a b eq
    change s(a.val.1,a.val.2) = s(b.val.1,b.val.2) at eq
    rcases Sym2.eq_iff.mp eq with ⟨p,q⟩ | ⟨p,q⟩
    · exact Subtype.ext (Prod.ext p q)
    · exact ((h.1 _ _ |>.mp a.property).2 (by rw [p,q];exact b.property)).elim
  · intro x y ne
    rw [D.underlying_adj]
    by_cases a : R x y
    · exact .inl ((arc _ _).mpr a)
    exact .inr ((arc _ _).mpr ((h.1 _ _).mpr ⟨ne.symm,a⟩))
  · intro x
    apply (D.king_iff x).mpr
    intro y
    simp only [arc]
    exact h.2 x y

def extend (R : V → V → Prop) : V ⊕ Bool → V ⊕ Bool → Prop
  | .inl x, .inl y => R x y
  | .inl _, .inr b => b = true
  | .inr b, .inl _ => b = false
  | .inr b, .inr c => b = true ∧ c = false

theorem add_pair (v : Nonempty V) (h : Royal R) : Royal (extend R) := by
  constructor
  · rintro (x | (_ | _)) (y | (_ | _)) <;> simp [extend]
    exact h.1 x y
  · rintro (x | (_ | _)) (y | (_ | _))
    · rcases h.2 x y with e | a | ⟨z,b,c⟩
      · exact .inl (congrArg Sum.inl e)
      · exact .inr (.inl a)
      · exact .inr (.inr ⟨.inl z,b,c⟩)
    · exact .inr (.inr ⟨.inr true,rfl,rfl,rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · obtain ⟨z⟩ := v
      exact .inr (.inr ⟨.inl z,rfl,rfl⟩)
    · exact .inr (.inr ⟨.inr false,⟨rfl,rfl⟩,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inl rfl

theorem transfer (e : W ≃ V) (h : Royal R) : Royal (fun x y => R (e x) (e y)) := by
  constructor
  · intro x y
    exact (h.1 _ _).trans (and_congr (not_congr e.injective.eq_iff) Iff.rfl)
  · intro x y
    rcases h.2 (e x) (e y) with a | b | ⟨z,p,q⟩
    · exact .inl (e.injective a)
    · exact .inr (.inl b)
    obtain ⟨w,rfl⟩ := e.surjective z
    exact .inr (.inr ⟨w,p,q⟩)

def six (x y : Fin 6) : Prop :=
  (x,y) ∈ ([(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,5),
    (3,4),(3,5),(4,0),(4,2),(4,5),(5,0),(5,1)] : List (Fin 6 × Fin 6))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
theorem six_royal : Royal six := by
  unfold Royal six
  decide +kernel

theorem exists_royal (n : ℕ) (pos : 0 < n) (h2 : n ≠ 2) (h4 : n ≠ 4) :
    ∃ R : Fin n → Fin n → Prop, Royal R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      refine ⟨fun _ _ => False,?_⟩
      unfold Royal
      decide
    by_cases base : n = 6
    · subst n
      exact ⟨six,six_royal⟩
    obtain ⟨R,h⟩ := ih (n-2) (by omega) (by omega) (by omega) (by omega)
    have count : Fintype.card (Fin n) = Fintype.card (Fin (n-2) ⊕ Bool) := by simp;omega
    exact ⟨_,transfer (Fintype.equivOfCardEq count) (add_pair ⟨⟨0,by omega⟩⟩ h)⟩

theorem all_kings (n : ℕ) (pos : 0 < n) (h2 : n ≠ 2) (h4 : n ≠ 4) :
    ∃ (E : Type) (D : DGraph (Fin n) E), Finite E ∧ D.Tournament ∧ ∀ x, D.King x := by
  obtain ⟨R,h⟩ := exists_royal n pos h2 h4
  let v : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  exact ⟨_,graph v R,inferInstance,realizes v h⟩

end Kings
end Xu
