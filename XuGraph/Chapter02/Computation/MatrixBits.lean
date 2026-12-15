import XuGraph.Chapter02.Computation.Certificates

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

theorem block_length (F : ℕ → Word) (h : ∀ i < n, (F i).length = m) :
    ((List.range n).flatMap F).length = n*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      ih (fun i hi => h _ (by omega)),h n (by omega),Nat.succ_mul]

theorem block_at (F : ℕ → Word) (h : ∀ i < n, (F i).length = m)
    (hi : i < n) (hj : j < m) :
    ((List.range n).flatMap F)[i*m+j]? = (F i)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have h' : ∀ i < n, (F i).length = m := fun i _ => h _ (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|a
    · rw [List.getElem?_append_right (by rw [block_length _ h'];omega),block_length _ h',
        Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left,ih h' a]
    rw [block_length _ h']
    have := Nat.mul_le_mul_right m a
    rw [Nat.succ_mul] at this
    omega

def grid (n m : ℕ) (R : ℕ → ℕ → Prop) : Word :=
  (List.range n).flatMap fun i => (List.range m).map fun j => bit (R i j)

def cell (x : Word) (m i j : ℕ) := x[i*m+j]? = some true

@[simp] theorem grid_length (n m : ℕ) (R : ℕ → ℕ → Prop) :
    (grid n m R).length = n*m := block_length _ (by simp)

theorem grid_cell {R : ℕ → ℕ → Prop} (hi : i < n) (hj : j < m) :
    cell (grid n m R) m i j ↔ R i j := by
  unfold cell grid
  rw [block_at _ (by simp) hi hj,List.getElem?_map,List.getElem?_range hj]
  simp

theorem grid_ext {x y : Word} (a : x.length = n*m) (b : y.length = n*m)
    (h : ∀ i < n, ∀ j < m, cell x m i j ↔ cell y m i j) : x = y := by
  apply word_ext (a.trans b.symm)
  intro k hk
  rw [a] at hk
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro t; simp [t] at hk)
  have e := h (k/m) ((Nat.div_lt_iff_lt_mul pos).mpr hk) (k%m) (Nat.mod_lt _ pos)
  rwa [cell,cell,Nat.mul_comm (k/m),Nat.div_add_mod] at e

theorem Calc.cellAt {a b : A → ℕ} (h : Calc Γ f) (l : Num Γ u)
    (i : Num Γ a) (j : Num Γ b) : Test Γ (fun x => cell (f x) (u x) (a x) (b x)) :=
  h.bitAt ((i.mul l).add j)

theorem Num.gridOf {R : A → ℕ → ℕ → Prop} (a : Num Γ u) (b : Num Γ v)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {i j : B → ℕ},
      Num Δ i → Num Δ j → (∀ y, i y < u (r y)) → (∀ y, j y < v (r y)) →
        Test Δ (fun y => R (r y) (i y) (j y))) :
    Calc Γ (fun x => grid (u x) (v x) (R x)) := by
  apply a.flatMap (F := fun x i => (List.range (v x)).map fun j => bit (R x i j))
  intro B Δ r e i hi vi
  apply (b.up e).bits (F := fun y j => R (r y) (i y) j)
  intro C Λ t d j hj vj
  exact h (e.trans d) (hi.up d) hj (fun z => vi _) vj

theorem Num.ball₂ {R : A → ℕ → ℕ → Prop} (a : Num Γ u) (b : Num Γ v)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {i j : B → ℕ},
      Num Δ i → Num Δ j → (∀ y, i y < u (r y)) → (∀ y, j y < v (r y)) →
        Test Δ (fun y => R (r y) (i y) (j y))) :
    Test Γ (fun x => ∀ i < u x, ∀ j < v x, R x i j) := by
  apply a.ball (R := fun x i => ∀ j < v x, R x i j)
  intro B Δ r e i hi vi
  apply (b.up e).ball (R := fun y j => R (r y) (i y) j)
  intro C Λ t d j hj vj
  exact h (e.trans d) (hi.up d) hj (fun z => vi _) vj


end

end Xu.Complexity.Stack
