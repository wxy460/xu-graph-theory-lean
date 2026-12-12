import XuGraph.Chapter02.IncidenceMinors

namespace Xu
open Matrix Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem integer_det {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℤ) :
    (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm

namespace DGraph
variable (D : DGraph V E)

omit [Fintype V] in
theorem reduced_gram (v : V) :
    D.reducedIncidence v * (D.reducedIncidence v)ᵀ =
      (D.deleteRow v * (D.deleteRow v)ᵀ).map (Int.castRingHom ℝ) := by
  rw [D.reduced_eq,Matrix.map_mul]
  rfl

theorem matrix_tree_int (c : D.Connected) (v : V) :
    (D.deleteRow v * (D.deleteRow v)ᵀ).det = (D.treeCount : ℤ) := by
  classical
  have h := D.matrix_tree c v
  rw [D.reduced_gram,integer_det] at h
  exact_mod_cast h

theorem cofactor_trees (c : D.Connected) (x y : V) :
    Cofactor.value (D.incidence * D.incidenceᵀ) x y = (D.treeCount : ℤ) := by
  rw [D.incidence_cofactor x y x,D.matrix_tree_int c]

end DGraph

namespace UGraph
variable (G : UGraph V E)

omit [Fintype V] [DecidableEq V] in
theorem orientation_count {D : DGraph V E} (o : G.IsOrientation D) :
    D.treeCount = G.treeCount := congrArg (fun H : UGraph V E => H.treeCount) o

theorem matrix_tree (c : G.Connected) {D : DGraph V E} (o : G.IsOrientation D) (v : V) :
    (D.deleteRow v * (D.deleteRow v)ᵀ).det = (G.treeCount : ℤ) := by
  have conn := D.connected_underlying.mpr ((show D.underlying = G from o).symm ▸ c)
  rw [D.matrix_tree_int conn,G.orientation_count o]

theorem laplace_tree (c : G.Connected) (x y : V) :
    Cofactor.value G.laplace x y = (G.treeCount : ℤ) := by
  let D := G.orient (fun _ => false)
  have o : G.IsOrientation D := G.orient_valid _
  rw [← o.laplace_eq,D.incidence_cofactor x y x,G.matrix_tree c o]

theorem minor_tree (c : G.Connected) (x : V) :
    (Cofactor.minor G.laplace x).det = (G.treeCount : ℤ) := by
  rw [← Cofactor.principal,G.laplace_tree c]

theorem real_minor_tree (c : G.Connected) (x : V) :
    (Cofactor.minor G.realLaplace x).det = (G.treeCount : ℝ) := by
  change ((Cofactor.minor G.laplace x).map (Int.castRingHom ℝ)).det = _
  rw [integer_det,G.minor_tree c]
  simp

theorem real_cofactor_tree (c : G.Connected) (x y : V) :
    Cofactor.value G.realLaplace x y = (G.treeCount : ℝ) := by
  have z (i : V) : ∑ j, G.realLaplace i j = 0 := by
    simp [realLaplace,← Int.cast_sum,G.laplace_sum]
  have t (i : V) : ∑ j, G.realLaplace j i = 0 := by
    have e : G.realLaplaceᵀ = G.realLaplace := by
      exact congrArg (fun M : Matrix V V ℤ => M.map (Int.castRingHom ℝ)) G.laplace_transpose
    rw [show (∑ j, G.realLaplace j i) = ∑ j, G.realLaplaceᵀ i j from rfl,e,z]
  rw [Cofactor.constant _ z t x y x x,Cofactor.principal,G.real_minor_tree c]

end UGraph
end Xu
