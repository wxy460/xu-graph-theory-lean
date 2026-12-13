import XuGraph.Chapter05.GaleShapley
import XuGraph.Chapter05.EqualityGraphs

namespace Xu.Assignment.Deferred
open Cases

variable {n : ℕ} {W : Type*} [LinearOrder W]

def StrongBlock (l r : Board n W) (p : Fin n → Fin n) (x z : Fin n) :=
  l x (p x) ≤ l x (p z) ∧ r z (p z) ≤ r x (p z) ∧
    (l x (p x) < l x (p z) ∨ r z (p z) < r x (p z))

instance {l r : Board n W} {p : Fin n → Fin n} {x z : Fin n} :
    Decidable (StrongBlock l r p x z) := by unfold StrongBlock;infer_instance

theorem strict_preferences {l r : Board n W} {p : Fin n → Fin n}
    (u : IsDiagonal p) (a : ∀ i, Function.Injective (l i))
    (b : ∀ j, Function.Injective fun i => r i j) (x z : Fin n) :
    StrongBlock l r p x z ↔ Blocks l r p x z := by
  constructor
  · rintro ⟨h,k,s⟩
    have d : x ≠ z := by
      rintro rfl
      simp at s
    exact ⟨lt_of_le_of_ne h (fun t => d (u.1 (a x t))),
      lt_of_le_of_ne k (fun t => d ((b _ t).symm))⟩
  exact fun h => ⟨h.1.le,h.2.le,.inl h.1⟩



def stableList (l r : Board n W) :=
  (orders n).filter fun p => decide (∀ x z, ¬ Blocks l r p x z)

theorem classified (l r : Board n W) (p : Fin n → Fin n) :
    p ∈ stableList l r ↔ Stable l r p := by simp [stableList,mem_orders,Stable]

theorem count (l r : Board n W) :
    {p | Stable l r p}.ncard = (stableList l r).length := by
  rw [show {p | Stable l r p} = (↑(stableList l r).toFinset : Set _) by ext; simp [classified],
    Set.ncard_coe_finset,stableList,List.toFinset_card_of_nodup ((unique_orders _).filter _)]

theorem figure520 : MaxWeight original (diagonal bookMax) ∧
    Blocks original original bookMax 0 3 ∧ Blocks original original bookMax 0 2 ∧
    ¬ Blocks original original bookMax 2 3 ∧ StrongBlock original original bookMax 2 3 ∧
    ¬ Stable original original bookMax :=
  ⟨maxima.1,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,fun h => h.2 0 3 (by decide +kernel)⟩

def exampleRun := galeShapley original original
def exampleResult : I → I := ![1,0,2,4,3]

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem result : exampleRun.held = diagonal exampleResult ∧
    Stable original original exampleResult ∧ score original exampleResult = 14 ∧
    exampleRun.steps.length = 10 := by
  refine ⟨by decide +kernel,⟨?_,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
  rw [IsDiagonal,← Finite.injective_iff_bijective]
  unfold Function.Injective
  decide +kernel

theorem stable_max : {p | Stable original original p}.ncard = 8 ∧
    (∀ p, Stable original original p → MaxWeight original (diagonal p)) ∧
    (∀ p : I → I, IsDiagonal p → ∃ x z, StrongBlock original original p x z) := by
  have u : ∀ p ∈ stableList original original, score original p = 14 := by
    have test : (stableList original original).all (fun p => decide (score original p = 14)) = true :=
      by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using test
  have v : ∀ p ∈ orders 5, ∃ x z, StrongBlock original original p x z := by
    have test : (orders 5).all (fun p => (allEdges 5).any (fun e =>
      decide (StrongBlock original original p e.1 e.2))) = true := by decide +kernel
    intro p m
    obtain ⟨a,_,t⟩ := List.any_eq_true.mp (List.all_eq_true.mp test p m)
    exact ⟨a.1,a.2,of_decide_eq_true t⟩
  refine ⟨(count _ _).trans (by decide +kernel),?_,fun p h => v p (mem_orders.mpr h)⟩
  intro p t
  refine ⟨diagonal_iff.mpr t.1,fun N h => ?_⟩
  rw [diagonal_weight]
  exact (range_of_weights h).2.trans_eq (u p ((classified _ _ _).mpr t)).symm

end Xu.Assignment.Deferred
