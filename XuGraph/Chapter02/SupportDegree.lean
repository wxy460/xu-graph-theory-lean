import XuGraph.Chapter02.IntegralCycles

namespace Xu.DGraph
open Matrix Finset
variable {V E : Type*} (D : DGraph V E) [DecidableEq V] [Fintype E]

theorem support_degree {f : E → ℝ} (h : D.CycleVector f) (x : V)
    {S : Finset E} (s : ∀ e, e ∈ S ↔ f e ≠ 0) :
    D.underlying.degreeOn S x ≠ 1 := by
  classical
  let a (e : E) := UGraph.multiplicity x (D.underlying.ends e)
  change ∑ e ∈ S, a e ≠ 1
  intro one
  obtain ⟨e,m,n⟩ : ∃ e ∈ S, a e ≠ 0 := by
    by_contra! z
    exact one_ne_zero (one.symm.trans (sum_eq_zero z))
  rw [← add_sum_erase _ _ m] at one
  have ae : a e = 1 := by omega
  have z : ∑ i ∈ S.erase e, a i = 0 := by omega
  have bal := D.incidence_flow f x
  rw [h x,sub_self,mulVec,dotProduct,sum_eq_single_of_mem e (mem_univ e)] at bal
  · have nz : D.realIncidence x e ≠ 0 := by
      by_cases t : D.tail e = x <;> by_cases p : D.head e = x <;>
        simp [a,underlying,UGraph.multiplicity,realIncidence,incidence,t,p] at ae ⊢
    exact (mul_ne_zero nz ((s e).mp m)) bal
  intro i _ ne
  by_cases b : i ∈ S
  · have zero := sum_eq_zero_iff.mp z i (mem_erase.mpr ⟨ne,b⟩)
    by_cases t : D.tail i = x <;> by_cases p : D.head i = x <;>
      simp [a,underlying,UGraph.multiplicity,realIncidence,incidence,t,p] at zero ⊢
  rw [not_ne_iff.mp (mt (s i).mpr b),mul_zero]

end Xu.DGraph

namespace Xu.SupportExample
open Finset

def graph : DGraph (Fin 4) (Fin 4) :=
  ⟨inferInstance,![(0,1),(1,2),(2,0),(2,3)]⟩

def vector : Fin 4 → ℤ := ![1,1,1,0]

theorem isolated :
    graph.CycleVector (fun e => (vector e : ℝ)) ∧ (fun e => (vector e : ℝ)) ≠ 0 ∧
    graph.underlying.degreeOn (univ.filter fun e => vector e ≠ 0) 3 = 0 ∧
    graph.underlying.degreeOn univ 3 = 1 := by
  refine ⟨(graph.integral_balance vector).mpr (by decide +kernel),?_,by decide +kernel,
    by decide +kernel⟩
  intro h
  have u := congrFun h 0
  norm_num [vector] at u

end Xu.SupportExample
