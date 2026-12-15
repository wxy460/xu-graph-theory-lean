import XuGraph.Chapter02.Computation.Fields
import XuGraph.Chapter02.Computation.VisitOrder

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

def costRows (n m : ℕ) (D : ℕ → ℕ → ℕ) :=
  (List.range n).flatMap fun i => fields m (D i)

theorem rows_succ (n m : ℕ) (D : ℕ → ℕ → ℕ) :
    costRows (n+1) m D = costRows n m D ++ fields m (D n) := by
  simp [costRows,List.range_succ]

theorem rows_after (n m : ℕ) (D : ℕ → ℕ → ℕ) (x : Word) (k : ℕ) :
    field (costRows n m D ++ x) (n*m+k) = field x k := by
  induction n generalizing x k with
  | zero => simp [costRows]
  | succ n ih => rw [rows_succ,List.append_assoc,Nat.succ_mul,add_assoc,ih,fields_after]

theorem rows_at (n m : ℕ) (D : ℕ → ℕ → ℕ) (x : Word) (hi : i < n) (hj : j < m) :
    field (costRows n m D ++ x) (i*m+j) = D i j := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [rows_succ,List.append_assoc]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · rw [rows_after,fields_at _ _ _ _ hj]
    exact ih _ lt

def costString (n : ℕ) (D : ℕ → ℕ → ℕ) (b : ℕ) : Word :=
  sep n ++ (costRows n n D ++ unary b)

theorem cost_string {d : Fin n → Fin n → ℕ} {D : ℕ → ℕ → ℕ}
    (h : ∀ a b, d a b = D a.val b.val) (k : ℕ) :
    encodeCosts n d k = costString n D k := by
  unfold encodeCosts costString costRows fields sep unary
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map,List.append_assoc]
  simp only [List.flatMap_map,h]

def orderField (x : Word) := field x 0

def costField (x : Word) (i j : ℕ) := field x (i * orderField x + j + 1)

def limitField (x : Word) := field x (orderField x * orderField x + 1)

@[simp] theorem order_read (n k : ℕ) (D : ℕ → ℕ → ℕ) :
    orderField (costString n D k) = n := field_zero ..

theorem cost_read (k : ℕ) (D : ℕ → ℕ → ℕ) (hi : i < n) (hj : j < n) :
    costField (costString n D k) i j = D i j := by
  rw [costField,order_read,costString,field_succ]
  exact rows_at _ _ _ _ hi hj

@[simp] theorem limit_read (n k : ℕ) (D : ℕ → ℕ → ℕ) :
    limitField (costString n D k) = k := by
  rw [limitField,order_read,costString,field_succ]
  exact (rows_after _ _ _ _ 0).trans (field_last k)

theorem read_costs (d : Fin n → Fin n → ℕ) (k : ℕ) :
    orderField (encodeCosts n d k) = n ∧ limitField (encodeCosts n d k) = k ∧
    ∀ a b, costField (encodeCosts n d k) a.val b.val = d a b := by
  let D (i j : ℕ) := if hi : i < n then if hj : j < n then d ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  have e (a b : Fin n) : d a b = D a.val b.val := by simp [D]
  rw [cost_string e]
  exact ⟨order_read ..,limit_read ..,fun a b =>
    (cost_read k D a.isLt b.isLt).trans (e a b).symm⟩

theorem Num.costStringOf {D : A → ℕ → ℕ → ℕ} (a : Num Γ u) (b : Num Γ v)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {i j : B → ℕ},
      Num Δ i → Num Δ j → Num Δ (fun y => D (r y) (i y) (j y))) :
    Calc Γ (fun x => costString (u x) (D x) (v x)) := by
  refine a.sepOf.append (Calc.append ?_ b.word)
  apply a.flatMap (F := fun x i => fields (u x) (D x i))
  intro B Δ r e i hi _
  apply (a.up e).flatMap (F := fun y j => sep (D (r y) (i y) j))
  intro C Λ t g j hj _
  exact (h (e.trans g) (hi.up g) hj).sepOf

theorem Calc.orderOf (h : Calc Γ f) : Num Γ (fun x => orderField (f x)) :=
  h.fieldAt (.const 0)

theorem Calc.limitOf (h : Calc Γ f) : Num Γ (fun x => limitField (f x)) :=
  h.fieldAt (h.orderOf.mul h.orderOf).succ

theorem Calc.costOf (h : Calc Γ f) (a : Num Γ u) (b : Num Γ v) :
    Num Γ (fun x => costField (f x) (u x) (v x)) :=
  h.fieldAt ((a.mul h.orderOf).add b).succ


end

end Xu.Complexity.Stack
