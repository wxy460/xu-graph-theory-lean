import XuGraph.Chapter02.Computation.Tests

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

theorem unary_sum (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).flatMap (fun i => unary (f i)) = unary (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp [unary]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,
        Finset.sum_range_succ,unary_add]

theorem Num.sum {F : A → ℕ → ℕ} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Num Δ (fun y => F (r y) (j y))) :
    Num Γ (fun x => ∑ i ∈ Finset.range (u x), F x i) := by
  apply (l.flatMap (F := fun x i => unary (F x i)) (by
    intro B Δ r e j hj v;exact h e hj v)).eq
  intro x
  exact unary_sum _ _

theorem Num.mul (hu : Num Γ u) (hv : Num Γ v) : Num Γ (fun x => u x * v x) := by
  apply (hu.sum (F := fun x _ => v x) (by
    intro B Δ r e _ _ _;exact hv.up e)).eq
  simp

theorem Num.pow (h : Num Γ u) (n : ℕ) : Num Γ (fun x => u x ^ n) := by
  induction n with
  | zero => simpa using (Num.const (Γ := Γ) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Num.poly (h : Num Γ u) (q : Polynomial ℕ) : Num Γ (fun x => q.eval (u x)) := by
  induction q using Polynomial.induction_on with
  | C a => simpa only [eval_C] using (Num.const (Γ := Γ) a)
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a _ =>
    simpa only [eval_mul,eval_C,eval_pow,eval_X] using (Num.const a).mul (h.pow (n+1))

theorem Num.find {R : A → ℕ → Prop} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Test Δ (fun y => R (r y) (j y)))
    (k : ∀ x, v x < u x) (e : ∀ x j, j < u x → (R x j ↔ j = v x)) :
    Num Γ v := by
  apply (l.sum (F := fun x i => if R x i then i else 0) (by
    intro B Δ r t j hj w
    exact (h t hj w).choose hj (Num.const 0))).eq
  intro x
  rw [Finset.sum_eq_single_of_mem (v x) (Finset.mem_range.mpr (k x))]
  · simp [e x _ (k x)]
  intro b hb ne
  exact if_neg ((e x b (Finset.mem_range.mp hb)).not.mpr ne)

theorem Num.div (hu : Num Γ u) (hv : Num Γ v) : Num Γ (fun x => u x / v x) := by
  apply hu.succ.find (R := fun x i =>
    (v x = 0 ∧ i = 0) ∨ (i*v x ≤ u x ∧ u x < (i+1)*v x))
  · intro B Δ r e j hj _
    have a := hu.up e
    have b := hv.up e
    exact ((b.equal (.const 0)).and (hj.equal (.const 0))).or
      (((hj.mul b).le a).and (a.lt (hj.succ.mul b)))
  · exact fun x => Nat.lt_succ_of_le (Nat.div_le_self _ _)
  intro x j _
  by_cases h : v x = 0
  · simp [h]
  rw [← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h),← Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)]
  omega

theorem Num.mod (hu : Num Γ u) (hv : Num Γ v) : Num Γ (fun x => u x % v x) :=
  (hu.sub (hv.mul (hu.div hv))).eq fun _ => Nat.mod_eq_sub_mul_div.symm

theorem Num.min (hu : Num Γ u) (hv : Num Γ v) : Num Γ (fun x => min (u x) (v x)) :=
  ((hu.le hv).choose hu hv).eq (fun _ => min_def .. |>.symm)

theorem Num.max (hu : Num Γ u) (hv : Num Γ v) : Num Γ (fun x => max (u x) (v x)) :=
  ((hu.le hv).choose hv hu).eq (fun _ => max_def .. |>.symm)

theorem Test.indicator (h : Test Γ P) [DecidablePred P] :
    Num Γ (fun x => if P x then 1 else 0) :=
  h.choose (.const 1) (.const 0)

theorem Test.language {P : Problem} (h : Test original (fun x => x ∈ P)) : Complexity.P P := by
  refine ⟨fun x => [bit (x ∈ P)],Calc.machine h,fun x => ?_⟩
  simp

end

end Xu.Complexity.Stack
