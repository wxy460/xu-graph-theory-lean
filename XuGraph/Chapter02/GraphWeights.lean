import XuGraph.Chapter02.ForestSize

namespace Xu
open Finset Matrix
variable {V E : Type*}

namespace DGraph
variable (D : DGraph V E)

abbrev VertexSpace (_ : DGraph V E) := V → ℝ
abbrev EdgeSpace (_ : DGraph V E) := E → ℝ
abbrev Weight (_ : DGraph V E) := E → ℝ

noncomputable def vertexBasis [Fintype V] : Module.Basis V ℝ D.VertexSpace := Pi.basisFun ℝ V
noncomputable def edgeBasis [Fintype E] : Module.Basis E ℝ D.EdgeSpace := Pi.basisFun ℝ E

theorem coordinate_expansion {X : Type*} [Fintype X] (f : X → ℝ) :
    (∑ i, f i • Pi.basisFun ℝ X i) = f := by
  simpa using (Pi.basisFun ℝ X).sum_repr f

theorem coordinate_orthogonal {X : Type*} [Fintype X] {i j : X} (ne : i ≠ j) :
    (Pi.basisFun ℝ X i) ⬝ᵥ (Pi.basisFun ℝ X j) = 0 := by
  classical
  simp [Pi.basisFun_apply,dotProduct,Pi.single_apply,ne.symm]

theorem vertex_dimension [Fintype V] : Module.finrank ℝ D.VertexSpace = D.order :=
  Module.finrank_pi ℝ

theorem edge_dimension [Fintype E] : Module.finrank ℝ D.EdgeSpace = D.size :=
  Module.finrank_pi ℝ

noncomputable def setWeight (w : D.Weight) (B : Finset E) : ℝ := ∑ e ∈ B, w e

variable [Fintype E]

noncomputable def outWeight (w : D.Weight) (S : Set V) : ℝ := by
  classical
  exact ∑ e, if D.Leaves S e then w e else 0

noncomputable def inWeight (w : D.Weight) (S : Set V) : ℝ := by
  classical
  exact ∑ e, if D.Enters S e then w e else 0

def weightMatrix {K : Type*} [AddCommMonoid K] [DecidableEq V] (w : E → K) : Matrix V V K :=
  Matrix.of fun x y => ∑ e, if D.ends e = (x,y) then w e else 0

theorem weightMatrix_one [DecidableEq V] :
    D.weightMatrix (fun _ => (1 : ℝ)) = D.adjMatrix.map (Nat.castRingHom ℝ) := by
  ext i j
  simp [weightMatrix,adjMatrix]

theorem weightMatrix_arc [DecidableEq V] {K : Type*} [AddCommMonoid K] (w : E → K)
    (inj : Function.Injective D.ends) (e : E) :
    D.weightMatrix w (D.tail e) (D.head e) = w e := by
  change (∑ a, if D.ends a = D.ends e then w a else 0) = w e
  rw [sum_eq_single e]
  · exact if_pos rfl
  · exact fun i _ h => if_neg (fun j => h (inj j))
  exact fun h => (h (mem_univ e)).elim

theorem weightMatrix_missing [DecidableEq V] {K : Type*} [AddCommMonoid K] (w : E → K)
    {x y : V} (h : ¬D.Arc x y) : D.weightMatrix w x y = 0 := by
  apply sum_eq_zero
  exact fun i _ => if_neg (fun e => h ⟨i,e⟩)

end DGraph

structure WeightedDigraph (V E : Type*) where
  graph : DGraph V E
  weight : graph.Weight

namespace WeightedDigraph
variable (D : WeightedDigraph V E)

def value (e : E) := D.weight e

noncomputable def length {x y : V} (p : D.graph.DirectedWalk x y) :=
  (p.edges.map D.weight).sum

variable [DecidableEq V] [Fintype E]

noncomputable def costMatrix : Matrix V V ℝ := D.graph.weightMatrix D.weight
noncomputable def distanceMatrix : Matrix V V ℝ := D.graph.weightMatrix D.weight

end WeightedDigraph
end Xu
