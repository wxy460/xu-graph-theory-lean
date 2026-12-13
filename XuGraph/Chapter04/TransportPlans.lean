import XuGraph.Chapter04.LabellingCost
import XuGraph.Chapter04.EdgeConnectivity

namespace Xu.CapacityNetwork
open Finset
open scoped Classical
variable {V E : Type*} (N : CapacityNetwork V E) {f g : E → ℝ}

def changeCapacity (c : E → ℝ) (h : ∀ e, 0 ≤ c e) : CapacityNetwork V E :=
  ⟨{ N.toNetwork with weight := c },h⟩

def updatedCut (c : E → ℝ) (h : ∀ e, 0 ≤ c e) (C : N.Cut) : (N.changeCapacity c h).Cut :=
  ⟨C.side,C.start,C.stop⟩

variable [Fintype E] [DecidableEq V]

def TransportPlan (f : E → ℝ) (v : ℝ) :=
  0 ≤ v ∧ N.Bounded f ∧ ∀ u, N.net f u =
    (if u = N.source then v else 0) - (if u = N.sink then v else 0)

variable [Fintype V]

theorem plan_iff {v : ℝ} :
    N.TransportPlan f v ↔ N.Flow f ∧ N.value f = v ∧ 0 ≤ v := by
  constructor
  · rintro ⟨l,b,r⟩
    refine ⟨⟨b,fun x i j => by simpa [i,j] using r x⟩,?_,l⟩
    simpa [value,N.distinct] using r N.source
  rintro ⟨h,rfl,l⟩
  refine ⟨l,h.1,fun x => ?_⟩
  by_cases i : x = N.source
  · simp [i,value,N.distinct]
  by_cases j : x = N.sink
  · simp [j,N.balance f h,N.distinct.symm]
  simp [i,j,h.2 x i j]

theorem maximum_plan (h : N.Maximum f) :
    N.TransportPlan f (N.value f) ∧ ∀ g v, N.TransportPlan g v → v ≤ N.value f := by
  have l := h.2 0 N.zero_flow
  have z : N.value 0 = 0 := by simp [value,net]
  rw [z] at l
  refine ⟨N.plan_iff.mpr ⟨h.1,rfl,l⟩,fun g v a => ?_⟩
  obtain ⟨b,rfl,_⟩ := N.plan_iff.mp a
  exact h.2 g b

theorem value_of_minimum (a : N.Maximum f) {C : N.Cut} (b : N.Minimum C) :
    N.value f = N.capacity C := (N.equal_iff_optimal a.1 C).mpr ⟨a,b⟩

omit [DecidableEq V] [Fintype V] in
theorem increased_cut {c : E → ℝ} (h : ∀ e, 0 ≤ c e) (C : N.Cut) (inc : ∀ e, N.weight e ≤ c e) :
    N.capacity C < (N.changeCapacity c h).capacity (N.updatedCut c h C) ↔
      ∃ e, N.graph.Leaves C.side e ∧ N.weight e < c e := by
  change (∑ e, if N.graph.Leaves C.side e then N.weight e else 0) <
    (∑ e, if N.graph.Leaves C.side e then c e else 0) ↔ _
  constructor
  · intro less
    by_contra! no
    apply less.not_ge
    exact sum_le_sum fun e _ => by split;exact no e ‹_›;exact le_rfl
  rintro ⟨e,i,l⟩
  exact sum_lt_sum (fun v _ => by split;exact inc v;exact le_rfl)
    ⟨e,mem_univ _,by simpa only [if_pos i]⟩

theorem improves_iff {c : E → ℝ} (h : ∀ e, 0 ≤ c e) (inc : ∀ e, N.weight e ≤ c e)
    (a : N.Maximum f) (b : (N.changeCapacity c h).Maximum g) :
    N.value f < N.value g ↔
      ∀ C, N.Minimum C → ∃ e, N.graph.Leaves C.side e ∧ N.weight e < c e := by
  let M := N.changeCapacity c h
  constructor
  · intro r C m
    apply (N.increased_cut h C inc).mp
    rw [← N.value_of_minimum a m]
    exact r.trans_le (M.weak_duality g b.1 (N.updatedCut c h C))
  intro r
  obtain ⟨_,C,_,m,_⟩ := M.max_flow_min_cut
  let B : N.Cut := ⟨C.side,C.start,C.stop⟩
  change N.value f < M.value g
  rw [M.value_of_minimum b m]
  have l := N.weak_duality f a.1 B
  rcases l.eq_or_lt with e|e
  · rw [e]
    exact (N.increased_cut h B inc).mpr (r B (N.optimal_of_equal f a.1 B e).2)
  apply e.trans_le
  change (∑ u, if N.graph.Leaves B.side u then N.weight u else 0) ≤
    (∑ u, if N.graph.Leaves B.side u then c u else 0)
  exact sum_le_sum fun v _ => by split;exact inc v;exact le_rfl

theorem unit_value (one : ∀ e, N.weight e = 1) (h : N.Maximum f) :
    N.value f = N.graph.localEdge N.source N.sink := by
  have eq (C : N.Cut) : N.capacity C = N.graph.outSize C.side := by
    simp only [capacity,DGraph.outSize,Nat.cast_sum,apply_ite Nat.cast,one,Nat.cast_zero,Nat.cast_one]
  obtain ⟨_,C,_,m,_⟩ := N.max_flow_min_cut
  have t : N.graph.LeastOut N.source N.sink C.side := by
    refine ⟨C.start,C.stop,fun S i j => ?_⟩
    have b := m ⟨S,i,j⟩
    rw [eq,eq] at b
    exact Nat.cast_le.mp b
  rw [N.value_of_minimum h m,N.graph.min_out_eq t,eq]

end Xu.CapacityNetwork
