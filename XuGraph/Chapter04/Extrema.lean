import XuGraph.Chapter04.CutValue
import Mathlib.Analysis.Convex.StdSimplex

namespace Xu.CapacityNetwork
open Set
open scoped Classical
noncomputable section

variable {V E : Type*} (N : CapacityNetwork V E) [Fintype E] [DecidableEq V]

def IntegralFlow (f : E → ℝ) := N.Flow f ∧ ∀ a, ∃ n : ℕ, f a = n

theorem continuous_net (v : V) : Continuous fun f => N.net f v := by
  apply continuous_finset_sum
  intro e _
  by_cases a : N.graph.tail e = v <;> by_cases b : N.graph.head e = v <;>
    simp only [a,b,if_true,if_false] <;> fun_prop

theorem continuous_value : Continuous N.value := N.continuous_net _

theorem compact : IsCompact {f | N.Flow f} := by
  let K := ⋂ v : V, ⋂ (_ : v ≠ N.source), ⋂ (_ : v ≠ N.sink), {f | N.net f v = 0}
  have c : IsClosed K := isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (N.continuous_net v) continuous_const
  have h : {f | N.Flow f} = Icc 0 N.weight ∩ K := by
    ext f
    simp only [K,mem_setOf_eq,Flow,mem_inter_iff,mem_Icc,mem_iInter,Pi.le_def,Pi.zero_apply]
    grind
  rw [h]
  exact isCompact_Icc.inter_right c

theorem maximum_exists : ∃ f, N.Maximum f := by
  obtain ⟨f,h,m⟩ := N.compact.exists_isMaxOn ⟨_,N.zero_flow⟩ N.continuous_value.continuousOn
  exact ⟨f,h,fun _ a => m a⟩

theorem finite_integral (i : N.Integral) : {f | N.IntegralFlow f}.Finite := by
  choose c hc using i
  let S (e : E) := (Nat.cast : ℕ → ℝ) '' Iic (c e)
  have h : ∀ e, (S e).Finite := fun e => (finite_Iic _).image _
  refine (Set.Finite.pi' h).subset ?_
  rintro f ⟨a,b⟩ e
  obtain ⟨l,t⟩ := b e
  have m := (a.1 e).2
  rw [t,hc] at m
  exact ⟨l,Nat.cast_le.mp m,t.symm⟩

theorem best_integer (i : N.Integral) :
    ∃ f, N.IntegralFlow f ∧ ∀ g, N.IntegralFlow g → N.value g ≤ N.value f := by
  have h : N.IntegralFlow 0 := ⟨N.zero_flow,fun _ => ⟨0,(Nat.cast_zero).symm⟩⟩
  obtain ⟨f,a,m⟩ := (N.finite_integral i).isCompact.exists_isMaxOn ⟨_,h⟩
    N.continuous_value.continuousOn
  exact ⟨_,a,fun _ t => m t⟩

end
end Xu.CapacityNetwork
