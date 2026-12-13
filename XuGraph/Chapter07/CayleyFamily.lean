import XuGraph.Chapter07.CayleyProduct

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Direct

variable {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)]
  {V : ι → Type*} {R : ∀ i, V i → V i → Prop}

theorem algebra (x y : ∀ i, P i) (i : ι) :
    (x * y) i = x i * y i ∧ (x⁻¹) i = (x i)⁻¹ ∧ (1 : ∀ i, P i) i = 1 := ⟨rfl,rfl,rfl⟩

def cartesian (R : ∀ i, V i → V i → Prop) (x y : ∀ i, V i) : Prop :=
  ∃ i, R i (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

omit [∀ i, Group (P i)] in
theorem order [Fintype ι] [DecidableEq ι] [∀ i, Fintype (P i)] :
    Fintype.card (∀ i, P i) = ∏ i, Fintype.card (P i) := Fintype.card_pi

variable [Nonempty ι]

def axes (S : ∀ i, Generators (P i)) : Generators (∀ i, P i) where
  carrier := {u | ∃ i, u i ∈ (S i).carrier ∧ ∀ j, j ≠ i → u j = 1}
  nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨s,h⟩ := (S i).nonempty
    exact ⟨Pi.mulSingle (M := P) i s,i,by simpa using h,fun _ t => Pi.mulSingle_eq_of_ne t s⟩
  excludes := by
    rintro ⟨i,h,_⟩
    exact (S i).excludes h

theorem union [DecidableEq ι] (S : ∀ i, Generators (P i)) :
    (axes S).carrier = ⋃ i, (Pi.mulSingle (M := P) i) '' (S i).carrier := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,h,r⟩
    refine ⟨i,_,h,?_⟩
    funext j
    by_cases e : j = i
    · subst j;exact Pi.mulSingle_eq_same _ _
    rw [Pi.mulSingle_eq_of_ne e,r j e]
  rintro ⟨i,s,h,rfl⟩
  exact ⟨i,by simpa using h,fun _ t => Pi.mulSingle_eq_of_ne t s⟩

def family (A : ∀ i, Model (R i) (P i)) : Model (cartesian R) (∀ i, P i) where
  label := Equiv.piCongrRight fun i => (A i).label
  steps := axes fun i => (A i).steps
  step x y := by
    change _ ↔ ∃ i, ((A i).label (x i))⁻¹ * (A i).label (y i) ∈ (A i).steps.carrier ∧
      ∀ j, j ≠ i → ((A j).label (x j))⁻¹ * (A j).label (y j) = 1
    simp only [cartesian,inv_mul_eq_one,Equiv.apply_eq_iff_eq]
    apply exists_congr
    intro i
    exact and_congr_left' ((A i).step _ _)

theorem factorization (A : ∀ i, Model (R i) (P i)) :
    Nonempty (Model (cartesian R) (∀ i, P i)) := ⟨family A⟩

universe u
theorem product {ι : Type u} [Nonempty ι] {V : ι → Type u}
    {R : ∀ i, V i → V i → Prop} (h : ∀ i, HasModel (R i)) :
    HasModel (cartesian R) := by
  unfold HasModel at *
  choose Q g q using h
  exact ⟨∀ i, Q i,_,⟨family fun i => Classical.choice (q i)⟩⟩

theorem symmetric (S : ∀ i, Generators (P i))
    (h : ∀ i, ∀ s ∈ (S i).carrier, s⁻¹ ∈ (S i).carrier) :
    ∀ s ∈ (axes S).carrier, s⁻¹ ∈ (axes S).carrier := by
  rintro s ⟨i,r,t⟩
  exact ⟨i,h i _ r,fun j v => by rw [Pi.inv_apply,t j v,inv_one]⟩

end Direct

end Cayley

end
end Xu
