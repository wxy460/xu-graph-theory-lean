import XuGraph.Chapter04.GlobalConnectivity

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {x y : V} {k : ℕ} {S : Set V}
namespace DGraph
variable (D : DGraph V E) [Fintype E]

def edgeConnectivity := sInf {j | ∃ S, D.DirectedCut S ∧ D.outSize S = j}
def KEdgeConnected (k : ℕ) := k ≤ D.edgeConnectivity
def LambdaCut (S : Set V) := D.DirectedCut S ∧ D.outSize S = D.edgeConnectivity

theorem edge_le (i : x ∈ S) (j : y ∉ S) : D.edgeConnectivity ≤ D.outSize S :=
  Nat.sInf_le (s := {m | ∃ T, D.DirectedCut T ∧ D.outSize T = m}) ⟨S,⟨⟨_,i⟩,⟨_,j⟩⟩,rfl⟩

theorem edge_subsingleton [Subsingleton V] : D.edgeConnectivity = 0 := by
  have p : {j | ∃ S, D.DirectedCut S ∧ D.outSize S = j} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨_,⟨⟨x,i⟩,⟨y,j⟩⟩,_⟩
    exact j (Subsingleton.elim x y ▸ i)
  rw [edgeConnectivity,p]
  exact Nat.sInf_empty

theorem edge_disconnected (h : ¬D.Strong) : D.edgeConnectivity = 0 := by
  rw [D.strong_iff_cut] at h
  push Not at h
  obtain ⟨S,⟨x,i⟩,⟨y,j⟩,m⟩ := h
  exact Nat.eq_zero_of_le_zero ((D.edge_le i (show y ∉ S from j)).trans
    (le_of_not_gt (fun r => ((D.out_pos S).mp r).ne_empty m)))

theorem lambda_exists [Nontrivial V] : ∃ S, D.LambdaCut S := by
  obtain ⟨a,b,d⟩ := exists_pair_ne V
  exact Nat.sInf_mem (s := {j | ∃ S, D.DirectedCut S ∧ D.outSize S = j})
    ⟨_,{a},⟨⟨a,rfl⟩,⟨b,d.symm⟩⟩,rfl⟩

theorem k_edge_iff [Nontrivial V] :
    D.KEdgeConnected k ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ D.outSize S := by
  refine ⟨fun h _ ⟨_,i⟩ ⟨y,j⟩ => le_trans h (D.edge_le i (show y ∉ _ from j)),fun h => ?_⟩
  obtain ⟨S,⟨i,j⟩,r⟩ := D.lambda_exists
  exact (h S i j).trans r.le

theorem strong_iff_edge_one [Nontrivial V] : D.Strong ↔ D.KEdgeConnected 1 := by
  rw [D.k_edge_iff,D.strong_iff_cut]
  simp_rw [← D.out_pos]
  rfl

variable [Fintype V]

theorem edge_local (d : x ≠ y) : D.edgeConnectivity ≤ D.localEdge x y := by
  obtain ⟨T,m⟩ := D.min_out_exists d
  rw [D.min_out_eq m]
  exact D.edge_le m.1 m.2.1

theorem edge_minimum [Nontrivial V] :
    IsLeast {j | ∃ x y, x ≠ y ∧ D.localEdge x y = j} D.edgeConnectivity := by
  obtain ⟨S,⟨⟨u,i⟩,⟨v,j⟩⟩,r⟩ := D.lambda_exists
  have d : u ≠ v := fun h => j (h ▸ i)
  refine ⟨⟨u,v,d,le_antisymm ((D.localEdge_le i (show v ∉ S from j)).trans r.le)
    (D.edge_local d)⟩,?_⟩
  rintro _ ⟨x,y,t,rfl⟩
  exact D.edge_local t

theorem edge_criterion [Nontrivial V] : D.KEdgeConnected k ↔
    ∀ u v, u ≠ v → k ≤ Chain.eta D.step u v := by
  refine ⟨fun h u v d => ?_,fun h => ?_⟩
  · rw [D.edge_menger d]
    exact le_trans h (D.edge_local d)
  obtain ⟨u,v,d,w⟩ := D.edge_minimum.1
  exact (h _ _ d).trans ((D.edge_menger d).trans w).le

theorem edge_paths [Nontrivial V] : D.KEdgeConnected k ↔
    ∀ u v, u ≠ v → Chain.EdgePaths D.step u v k := by
  rw [D.edge_criterion]
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun d =>
    (D.eta_iff d _).trans (D.edge_paths_iff d _).symm

variable [DecidableEq V]

omit [Fintype V] in
theorem leaves_one (x : V) : D.outSize {x} ≤ D.outDegree x := by
  apply sum_le_sum
  intro e _
  by_cases i : D.tail e = x <;> simp [Leaves,i]
  split <;> simp

omit [Fintype V] in
theorem enters_one (x : V) : D.inSize {x} ≤ D.inDegree x := by
  apply sum_le_sum
  intro e _
  by_cases i : D.head e = x <;> simp [Enters,i]
  split <;> simp

theorem edge_minDegree : D.edgeConnectivity ≤ D.minDegree := by
  cases subsingleton_or_nontrivial V with
  | inl t => rw [D.edge_subsingleton];exact Nat.zero_le _
  | inr t =>
    apply le_min
    · apply le_inf' univ_nonempty
      intro x _
      obtain ⟨y,b⟩ := exists_ne x
      exact (D.edge_le (S := {x}) (x := x) (y := y) rfl b).trans (D.leaves_one x)
    apply le_inf' univ_nonempty
    intro x _
    obtain ⟨y,b⟩ := exists_ne x
    exact (D.edge_le (S := ({x} : Set V)ᶜ) (x := y) (y := x) b (fun h => h rfl)).trans
      (by rw [D.complement_out]; exact D.enters_one x)

end DGraph
end
end Xu
