import XuGraph.Chapter02.Computation.Certificates

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

def pad (x : Word) (m : ℕ) := x ++ unary (m-x.length)

theorem pad_length {w : Word} (h : w.length ≤ m) : (pad w m).length = m := by
  simp [pad,h]

theorem take_pad (w : Word) (m : ℕ) : (pad w m).take w.length = w := List.take_left

def sep (n : ℕ) := unary n ++ [false]

def field : Word → ℕ → ℕ
  | [],_ => 0
  | true :: x,k => field x k + if k = 0 then 1 else 0
  | false :: _,0 => 0
  | false :: x,k+1 => field x k

theorem zeros_eq (x : Word) : x.count false =
    ∑ i ∈ Finset.range x.length, if ¬ x[i]? = some true then 1 else 0 := by
  induction x with
  | nil => simp
  | cons b r ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.count_cons,ih]
    cases b <;> simp <;> apply Finset.sum_congr rfl <;> intro i _ <;> by_cases v : r[i]? = some true <;> simp [v]

theorem field_eq (x : Word) (k : ℕ) : field x k =
    ∑ i ∈ Finset.range x.length, if x[i]? = some true ∧ (x.take i).count false = k
      then 1 else 0 := by
  induction x generalizing k with
  | nil => simp [field]
  | cons b r ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    cases b with
    | false =>
      cases k with
      | zero => simp [field]
      | succ k => simp [field,ih]
    | true => simp [field,ih,eq_comm (a := 0) (b := k)]

@[simp] theorem field_zero (n : ℕ) (x : Word) : field (sep n ++ x) 0 = n := by
  induction n with
  | zero => simp [sep,unary,field]
  | succ n ih => rw [show sep (n+1) = true :: sep n from rfl,List.cons_append,field,ih];simp

@[simp] theorem field_succ (n k : ℕ) (x : Word) : field (sep n ++ x) (k+1) = field x k := by
  induction n with
  | zero => simp [sep,unary,field]
  | succ n ih => rw [show sep (n+1) = true :: sep n from rfl,List.cons_append,field,ih];simp

@[simp] theorem field_last (n : ℕ) : field (unary n) 0 = n := by
  induction n <;> simp_all [unary_succ,field,show unary 0 = [] from rfl]

theorem Calc.zeros (a : Calc Γ f) : Num Γ (fun x => (f x).count false) := by
  apply (a.length.sum (F := fun x i => if ¬ (f x)[i]? = some true then 1 else 0) (by
    intro B Δ r e i hi _
    exact ((a.up e).bitAt hi).not.indicator)).eq
  exact fun _ => (zeros_eq _).symm

theorem Calc.fieldAt (a : Calc Γ f) (c : Num Γ u) :
    Num Γ (fun x => field (f x) (u x)) := by
  apply (a.length.sum (F := fun x i =>
    if (f x)[i]? = some true ∧ ((f x).take i).count false = u x then 1 else 0) (by
      intro B Δ r e i hi _
      exact (((a.up e).bitAt hi).and (((a.up e).take hi).zeros.equal (c.up e))).indicator)).eq
  exact fun _ => (field_eq _ _).symm

theorem Num.word (h : Num Γ u) : Calc Γ (fun x => unary (u x)) := h

theorem Num.sepOf (h : Num Γ u) : Calc Γ (fun x => sep (u x)) :=
  h.word.append (.const [false])

def fields (n : ℕ) (F : ℕ → ℕ) := (List.range n).flatMap fun i => sep (F i)

@[simp] theorem fields_length (n : ℕ) (F : ℕ → ℕ) :
    (fields n F).length = (∑ i ∈ Finset.range n, F i) + n := by
  induction n with
  | zero => simp [fields]
  | succ n ih =>
    rw [show fields (n+1) F = fields n F ++ sep (F n) by
      simp [fields,List.range_succ],List.length_append,ih,Finset.sum_range_succ]
    simp only [sep,List.length_append,unary_length,List.length_singleton]
    omega

theorem fields_after (n : ℕ) (F : ℕ → ℕ) (x : Word) (k : ℕ) :
    field (fields n F ++ x) (n+k) = field x k := by
  induction n generalizing x k with
  | zero => simp [fields]
  | succ n ih =>
    rw [show fields (n+1) F = fields n F ++ sep (F n) by
      simp [fields,List.range_succ],List.append_assoc,
      show n+1+k = n+(k+1) by omega,ih,field_succ]

theorem fields_at (n : ℕ) (F : ℕ → ℕ) (x : Word) (i : ℕ) (hi : i < n) :
    field (fields n F ++ x) i = F i := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [show fields (n+1) F = fields n F ++ sep (F n) by
      simp [fields,List.range_succ],List.append_assoc]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact (fields_after _ _ _ 0).trans (field_zero _ _)
    exact ih _ lt


end

end Xu.Complexity.Stack
