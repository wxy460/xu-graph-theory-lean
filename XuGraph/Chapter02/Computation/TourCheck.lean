import XuGraph.Chapter02.Computation.CostRoute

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

def TourCheck (x y : Word) :=
  let n := orderField x
  let D := costField x
  let k := limitField x
  let p := chosen (y.take (n*n)) n
  3 ≤ n ∧ costString n D k = x ∧ Deltas n D ∧ Permutes n p ∧ tourSum D n p ≤ k

theorem tour_algorithm (a : Calc Γ f) (b : Calc Γ g) :
    Test Γ (fun x => TourCheck (f x) (g x)) := by
  have l := a.orderOf
  have c := b.take (l.mul l)
  have d := l.costStringOf a.limitOf (D := fun x => costField (f x))
    (by intro B Δ r e i j hi hj;exact (a.up e).costOf hi hj)
  exact ((Num.const 3).le l).and ((d.equal a).and (a.deltas.and
    ((c.permutes l).and ((a.tourTotal c).le a.limitOf))))

theorem ticket_sum {D : ℕ → ℕ → ℕ} (hn : 0 < n) (d : Permutes n t) :
    tourSum D n (chosen (ticket n t) n) = tourSum D n t := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [chosen_ticket d (Finset.mem_range.mp hi),chosen_ticket d (forward_lt hn i)]

theorem tour_correct (x : Word) :
    x ∈ salesmanLanguage ↔ ∃ y : Word, y.length = x.length^2 ∧ TourCheck x y := by
  constructor
  · rintro ⟨n,d,k,low,m,rfl,z,l,h,b⟩
    obtain ⟨t,a,p⟩ := order_of_visits h
    obtain ⟨o,u,e⟩ := read_costs d k
    have E (i j) := (e i j).symm
    have c : n ≤ (encodeCosts n d k).length := by simp [encodeCosts]
    refine ⟨pad (ticket n t) ((encodeCosts n d k).length^2),pad_length ?_,?_⟩
    · rw [ticket_length,sq]
      exact Nat.mul_le_mul c c
    simp only [TourCheck,o,u]
    rw [show n*n = (ticket n t).length from (ticket_length n t).symm,take_pad]
    refine ⟨low,(cost_string E k).symm,(deltas_iff E).mpr m,ticket_ok a,?_⟩
    rw [ticket_sum (by omega) a,← via_sum E h p]
    exact b
  rintro ⟨y,_,low,rep,d,a,v⟩
  let n := orderField x
  let D (i j : Fin n) := costField x i.val j.val
  have E : ∀ i j, D i j = costField x i.val j.val := fun _ _ => rfl
  obtain ⟨z,l,h,p⟩ := visits_of_order (by omega) a
  exact ⟨n,D,limitField x,low,(deltas_iff E).mp d,(cost_string E _).trans rep,z,l,h,
    (via_sum E h p).trans_le v⟩

theorem salesman_np : NP salesmanLanguage :=
  np_of_check (X^2) TourCheck (fun h l => tour_algorithm h l)
    (by simpa only [eval_pow,eval_X] using tour_correct)


end

end Xu.Complexity.Stack
