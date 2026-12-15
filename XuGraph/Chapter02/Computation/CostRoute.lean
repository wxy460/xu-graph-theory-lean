import XuGraph.Chapter02.Computation.CostFormat
import XuGraph.Chapter02.Computation.HamiltonCheck

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
open Salesman
variable {t : ℕ → ℕ} {x : Fin n} {xs : List (Fin n)}

theorem via_steps (d : Fin n → Fin n → ℕ) (x : Fin n) (xs : List (Fin n)) (z : Fin n)
    (f : ℕ → ℕ) (h : ∀ i (hi : i < xs.length + 1),
      d ((x :: (xs ++ [z]))[i]'(by simp;omega))
        ((x :: (xs ++ [z]))[i+1]'(by simp;omega)) = f i) :
    via d x xs z = ∑ i ∈ Finset.range (xs.length+1), f i := by
  induction xs generalizing x f with
  | nil => simpa [via] using h 0 (by simp)
  | cons y l ih =>
    have first : d x y = f 0 := h 0 (by simp)
    rw [via,first,List.length_cons,Finset.sum_range_succ',add_comm]
    exact congrArg (· + f 0) (ih y (fun i => f (i+1)) (fun i hi => h (i+1) (by simp;omega)))

def tourSum (D : ℕ → ℕ → ℕ) (n : ℕ) (p : ℕ → ℕ) :=
  ∑ i ∈ Finset.range n, D (p i) (p (forward n i))

theorem via_sum {d : Fin n → Fin n → ℕ} {D : ℕ → ℕ → ℕ}
    (e : ∀ a b, d a b = D a.val b.val) (h : Visits x xs) (p : Position x xs t) :
    via d x xs x = tourSum D n t := by
  have l := h.length
  rw [Fintype.card_fin] at l
  apply Eq.trans (via_steps _ _ _ _ (fun i => D (t i) (t (forward n i))) ?_)
  · rw [l];rfl
  intro i hi
  obtain ⟨_,a,b⟩ := pos_first p h i (by omega)
  rw [e]
  exact congrArg₂ D a b

def Deltas (n : ℕ) (D : ℕ → ℕ → ℕ) :=
  (∀ i < n, D i i = 0) ∧ (∀ i < n, ∀ j < n, D i j = D j i) ∧
    ∀ i < n, ∀ j < n, ∀ k < n, D i k ≤ D i j + D j k

theorem deltas_iff {d : Fin n → Fin n → ℕ} {D : ℕ → ℕ → ℕ}
    (e : ∀ a b, d a b = D a.val b.val) : Deltas n D ↔ Distances d := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨fun i => ?_,fun i j => ?_,fun _ _ => Nat.zero_le _,fun i j k => ?_⟩
    · rw [e];exact a _ i.isLt
    · rw [e,e j];exact b _ i.isLt _ j.isLt
    rw [e,e i j,e j]
    exact c _ i.isLt _ j.isLt _ k.isLt
  intro h
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_,fun i hi j hj k hk => ?_⟩
  · simpa only [e] using h.self ⟨i,hi⟩
  · simpa only [e] using h.symm ⟨i,hi⟩ ⟨j,hj⟩
  simpa only [e] using h.triangle ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩

theorem Calc.deltas (a : Calc Γ f) : Test Γ (fun x => Deltas (orderField (f x)) (costField (f x))) := by
  have b := a.orderOf
  refine Test.and ?_ (Test.and ?_ ?_)
  · apply b.ball (R := fun x i => costField (f x) i i = 0)
    intro B Δ r e i hi _
    exact ((a.up e).costOf hi hi).equal (.const 0)
  · apply b.ball₂ b (R := fun x i j => costField (f x) i j = costField (f x) j i)
    intro B Δ r e i j hi hj _ _
    exact ((a.up e).costOf hi hj).equal ((a.up e).costOf hj hi)
  apply b.ball₂ b (R := fun x i j => ∀ k < orderField (f x),
    costField (f x) i k ≤ costField (f x) i j + costField (f x) j k)
  intro B Δ r e i j hi hj _ _
  apply (b.up e).ball (R := fun y k => costField (f (r y)) (i y) k ≤
    costField (f (r y)) (i y) (j y) + costField (f (r y)) (j y) k)
  intro C Λ w d k hk _
  have t := a.up (e.trans d)
  exact (t.costOf (hi.up d) hk).le
    ((t.costOf (hi.up d) (hj.up d)).add (t.costOf (hj.up d) hk))

theorem Calc.tourTotal (a : Calc Γ f) (b : Calc Γ g) : Num Γ (fun x =>
    tourSum (costField (f x)) (orderField (f x)) (chosen (g x) (orderField (f x)))) := by
  apply a.orderOf.sum (F := fun x i =>
    let n := orderField (f x)
    costField (f x) (chosen (g x) n i) (chosen (g x) n (forward n i)))
  intro B Δ r e i hi _
  have c := a.orderOf.up e
  exact (a.up e).costOf ((b.up e).chosenAt c hi) ((b.up e).chosenAt c (c.forwardOf hi))


end

end Xu.Complexity.Stack
