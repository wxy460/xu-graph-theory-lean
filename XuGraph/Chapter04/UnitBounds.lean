import XuGraph.Chapter04.FlowRemainder

namespace Xu.DGraph
open scoped Classical
variable {V E : Type*} (D : DGraph V E) [Fintype V] [Fintype E] {x y : V}

theorem weak_menger (d : x ≠ y) : Chain.eta D.step x y ≤ D.localEdge x y := by
  apply csSup_le (s := {j | Chain.EdgePaths D.step x y j}) ⟨0,Chain.EdgePaths.zero⟩
  exact fun _ h => D.packing_le_local d h

theorem solution_equality (d : x ≠ y) :
    ∃ f B, (D.unitNetwork d).IntegralFlow f ∧ (D.unitNetwork d).Maximum f ∧
      (D.unitNetwork d).Minimum B ∧ (D.unitNetwork d).value f = (D.unitNetwork d).capacity B :=
  (D.unitNetwork d).integral_max_flow (D.unit_integral d)

theorem integral_bounds (d : x ≠ y) {f : E ⊕ V → ℝ}
    (a : (D.unitNetwork d).IntegralFlow f) (B : (D.unitNetwork d).Cut) :
    (D.unitNetwork d).value f ≤ Chain.eta D.step x y ∧
      (D.localEdge x y : ℝ) ≤ (D.unitNetwork d).capacity B := by
  rw [D.unit_capacity, D.edge_menger d]
  obtain ⟨S,m⟩ := D.min_out_exists d
  have h := (D.unitNetwork d).weak_duality (f := f) a.1
    (⟨S,m.1,m.2.1⟩ : (D.unitNetwork d).Cut)
  rw [D.unit_capacity] at h
  rw [D.min_out_eq m]
  exact ⟨h,Nat.cast_le.mpr (m.2.2 _ B.start B.stop)⟩

end Xu.DGraph
