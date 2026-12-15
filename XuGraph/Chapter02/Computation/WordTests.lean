import XuGraph.Chapter02.Computation.Arithmetic

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

theorem flat_bits {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun i => [f i]) = xs.map f := by
  induction xs <;> simp_all

theorem Num.bits {F : A → ℕ → Prop} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Test Δ (fun y => F (r y) (j y))) :
    Calc Γ (fun x => (List.range (u x)).map (fun i => bit (F x i))) := by
  exact (l.flatMap (F := fun x i => [bit (F x i)]) (by
    intro B Δ r e j hj v; exact h e hj v)).eq (fun _ => flat_bits _ _)

theorem word_ext {x y : Word} (l : x.length = y.length)
    (h : ∀ i < x.length, x[i]? = some true ↔ y[i]? = some true) : x = y := by
  apply List.ext_getElem l
  intro i hi hj
  have a := h i hi
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at a
  cases a₁ : x[i] <;> cases a₂ : y[i] <;> simp [a₁,a₂] at a ⊢

theorem Calc.build (l : Num Γ (fun x => (f x).length))
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < (f (r y)).length) →
        Test Δ (fun y => (f (r y))[j y]? = some true)) :
    Calc Γ f := by
  apply (l.bits (F := fun x i => (f x)[i]? = some true) h).eq
  intro x
  symm
  exact word_ext (by simp) (by intro i hi;simp [List.getElem?_range hi])

theorem Calc.take (h : Calc Γ f) (l : Num Γ u) :
    Calc Γ (fun x => (f x).take (u x)) := by
  apply Calc.build
  · simpa only [List.length_take] using l.min h.length
  intro B Δ r e j hj v
  apply ((h.up e).bitAt hj).eq
  intro y
  have w := v y
  simp only [List.length_take,lt_min_iff] at w
  rw [List.getElem?_take,if_pos w.1]

theorem Calc.equal (h : Calc Γ f) (l : Calc Γ g) :
    Test Γ (fun x => f x = g x) := by
  have a := h.length.ball (R := fun x i => (f x)[i]? = some true ↔ (g x)[i]? = some true) (by
    intro B Δ r e j hj _
    exact ((h.up e).bitAt hj).iff ((l.up e).bitAt hj))
  apply ((h.length.equal l.length).and a).eq
  intro x
  exact ⟨fun ⟨hl,q⟩ => word_ext hl q, fun q => by simp [q]⟩

def pick (n : ℕ) (R : ℕ → Prop) := ∑ i ∈ Finset.range n, if R i then i else 0

theorem pick_spec {R : ℕ → Prop} (v : i < n) (h : ∀ j < n, R j ↔ j = i) :
    pick n R = i := by
  unfold pick
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr v)]
  · simp [h i v]
  intro j hj ne
  exact if_neg ((h j (Finset.mem_range.mp hj)).not.mpr ne)

theorem Num.pickOf {R : A → ℕ → Prop} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Test Δ (fun y => R (r y) (j y))) :
    Num Γ (fun x => pick (u x) (R x)) := by
  apply l.sum (F := fun x i => if R x i then i else 0)
  intro B Δ r e j hj v
  exact (h e hj v).choose hj (Num.const 0)


end

end Xu.Complexity.Stack
