import XuGraph.Chapter04.DistanceLayers

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) [Fintype V] [Fintype E] [DecidableEq V]

theorem incomplete_bound (s : D.Simple) (h : ¬∀ x y, x ≠ y → D.Arc x y) :
    D.minOut + D.minIn + 2 ≤ D.order + D.vertexConnectivity := by
  push Not at h
  obtain ⟨S,m,r⟩ := Chain.connectivity_noncomplete (R := D.step) h
  obtain ⟨A,B,g,t⟩ := m.gap
  obtain ⟨x,i⟩ := g.left
  obtain ⟨y,j⟩ := g.right
  have a := D.out_bound_by_nonneighbors s (B := B) (x := x)
    (fun w => disjoint_left.mp g.disjoint i w) (g.missing x i)
  have b := D.reverse.out_bound_by_nonneighbors (D.reverse_simple s) (B := A) (x := y)
    (fun w => disjoint_left.mp g.disjoint w j) (fun z l p => g.missing _ l y j (D.reverse_arc.mp p))
  rw [(D.reverse_degrees y).1] at b
  have p : D.minOut ≤ D.outDegree x := inf'_le _ (mem_univ _)
  have q : D.minIn ≤ D.inDegree y := inf'_le _ (mem_univ _)
  unfold order at *
  unfold vertexConnectivity
  omega

theorem complete_bound (s : D.Simple) [Nontrivial V] (h : ∀ x y, x ≠ y → D.Arc x y) :
    D.minOut + D.minIn + 2 ≤ D.order + 2 * D.vertexConnectivity := by
  obtain ⟨x⟩ := D.vertices
  have a := D.out_bound_by_nonneighbors s (x := x) (B := ∅) (by simp) (by simp)
  have b := D.reverse.out_bound_by_nonneighbors (D.reverse_simple s) (x := x) (B := ∅) (by simp) (by simp)
  rw [(D.reverse_degrees x).1] at b
  have p : D.minOut ≤ D.outDegree x := inf'_le _ (mem_univ _)
  have q : D.minIn ≤ D.inDegree x := inf'_le _ (mem_univ _)
  have z : 1 < Fintype.card V := Fintype.one_lt_card
  rw [D.vertex_complete h]
  unfold order at *
  omega

theorem size_by_diameter [Nontrivial V] (s : D.Simple) {r : ℕ} (h : D.diameter = r) :
    D.vertexConnectivity * r + D.minOut + D.minIn + 2 ≤ D.order + 3 * D.vertexConnectivity := by
  by_cases p : 3 ≤ r
  · obtain ⟨x,y,i⟩ := Chain.diametral D.step D.vertices
    have a := D.far_pair s (x := x) (y := y) (m := r-3)
      (by rw [Nat.sub_add_cancel p];exact i.trans h)
    have b : D.vertexConnectivity * r = D.vertexConnectivity * (r-3) + D.vertexConnectivity * 3 :=
      by rw [← Nat.mul_add,Nat.sub_add_cancel p]
    omega
  by_cases l : ∀ x y, x ≠ y → D.Arc x y
  · have c := D.complete_bound s l
    have u : r = 1 := ENat.coe_inj.mp (h.symm.trans (D.diameter_one.mpr l))
    rw [u,mul_one]
    omega
  have c := D.incomplete_bound s l
  have v := Nat.mul_le_mul_left D.vertexConnectivity (show r ≤ 2 by omega)
  omega

theorem diameter_order [Nontrivial V] (s : D.Simple) (h : D.Strong) :
    D.vertexConnectivity * D.diameter.toNat + D.minOut + D.minIn + 2 ≤
      D.order + 3 * D.vertexConnectivity :=
  D.size_by_diameter s (ENat.coe_toNat (D.diameter_finite.mpr h)).symm

end Xu.DGraph

namespace Xu.SingleVertex

def D : DGraph Unit Empty := ⟨inferInstance,Empty.elim⟩

theorem exception : D.Simple ∧ D.Strong ∧ D.order = 1 ∧ D.vertexConnectivity = 0 ∧
    D.order + 3 * D.vertexConnectivity <
    D.vertexConnectivity * D.diameter.toNat + D.minOut + D.minIn + 2 := by
  have m := Chain.connectivity_bound D.step
  rw [Fintype.card_unit] at m
  have k : D.vertexConnectivity = 0 := Nat.eq_zero_of_le_zero m
  refine ⟨⟨fun e => e.elim,fun e => e.elim⟩,fun x y => by cases x;cases y;exact .refl,
    Fintype.card_unit,k,?_⟩
  rw [k,zero_mul,DGraph.order,Fintype.card_unit]
  omega

end Xu.SingleVertex
