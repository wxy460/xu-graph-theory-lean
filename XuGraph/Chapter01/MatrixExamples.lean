import XuGraph.Chapter01.IncidenceCofactors

namespace Xu.MatrixExamples
open Matrix

def four : DGraph (Fin 4) (Fin 7) :=
  ⟨inferInstance,![(0,1),(0,1),(2,1),(2,3),(3,0),(2,0),(3,3)]⟩

theorem four_adj :
    four.adjMatrix =
      !![0,2,0,0;
         0,0,0,0;
         1,1,0,1;
         1,0,0,1] := by
  apply Matrix.ext
  decide +kernel

theorem four_base_adj :
    four.underlying.adjMatrix =
      !![0,2,1,1;
         2,0,1,0;
         1,1,0,1;
         1,0,1,2] := by
  apply Matrix.ext
  decide +kernel

theorem figure163 :
    four.underlying.endpointMatrix =
      !![1,1,0,0,1,1,0;
         1,1,1,0,0,0,0;
         0,0,1,1,0,1,0;
         0,0,0,1,1,0,2] := by
  apply Matrix.ext
  decide +kernel

theorem loop_discrepancy :
    four.underlying.incidence 3 6 = 1 ∧ four.underlying.endpointMatrix 3 6 = 2 ∧
    (∑ x, four.underlying.incidence x 6) = 1 ∧
    (∑ e, four.underlying.incidence 3 e) + 1 = four.underlying.degree 3 := by
  decide +kernel

def six : DGraph (Fin 6) (Fin 9) :=
  ⟨inferInstance,![(0,1),(0,4),(4,3),(4,5),(3,2),(3,5),(5,2),(1,2),(1,3)]⟩

theorem six_adj :
    six.adjMatrix =
      !![0,1,0,0,1,0;
         0,0,1,1,0,0;
         0,0,0,0,0,0;
         0,0,1,0,0,1;
         0,0,0,1,0,1;
         0,0,1,0,0,0] := by
  apply Matrix.ext
  decide +kernel

theorem six_base_adj :
    six.underlying.adjMatrix =
      !![0,1,0,0,1,0;
         1,0,1,1,0,0;
         0,1,0,1,0,1;
         0,1,1,0,1,1;
         1,0,0,1,0,1;
         0,0,1,1,1,0] := by
  apply Matrix.ext
  decide +kernel

theorem six_incidence :
    six.incidence =
      !![1,1,0,0,0,0,0,0,0;
         -1,0,0,0,0,0,0,1,1;
         0,0,0,0,-1,0,-1,-1,0;
         0,0,-1,0,1,1,0,0,-1;
         0,-1,1,1,0,0,0,0,0;
         0,0,0,-1,0,-1,1,0,0] := by
  apply Matrix.ext
  decide +kernel

theorem six_base_incidence :
    six.underlying.incidence =
      !![1,1,0,0,0,0,0,0,0;
         1,0,0,0,0,0,0,1,1;
         0,0,0,0,1,0,1,1,0;
         0,0,1,0,1,1,0,0,1;
         0,1,1,1,0,0,0,0,0;
         0,0,0,1,0,1,1,0,0] := by
  apply Matrix.ext
  decide +kernel

theorem six_laplace :
    six.underlying.laplace =
      !![2,-1,0,0,-1,0;
         -1,3,-1,-1,0,0;
         0,-1,3,-1,0,-1;
         0,-1,-1,4,-1,-1;
         -1,0,0,-1,3,-1;
         0,0,-1,-1,-1,3] := by
  apply Matrix.ext
  decide +kernel

theorem six_gram : six.incidence * six.incidenceᵀ = six.underlying.laplace :=
  six.laplace_eq.symm

set_option maxHeartbeats 900000 in
theorem six_cofactor : Cofactor.value (six.incidence * six.incidenceᵀ) 0 0 = 66 := by
  rw [six_gram,six_laplace,Cofactor.value,adjugate_fin_succ_eq_det_submatrix]
  simp only [det_succ_row_zero (n := 4),det_succ_row_zero (n := 3),det_fin_three,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide +kernel

def withoutLoop : DGraph (Fin 4) (Fin 6) :=
  ⟨inferInstance,![(0,1),(0,1),(2,1),(2,3),(3,0),(2,0)]⟩

theorem withoutLoop_incidence :
    withoutLoop.incidence =
      !![1,1,0,0,-1,-1;
         -1,-1,-1,0,0,0;
         0,0,1,1,0,1;
         0,0,0,-1,1,0] := by
  apply Matrix.ext
  decide +kernel

theorem negative_sum :
    (∑ a, min (six.incidence 1 a) 0) = -1 ∧ six.inDegree 1 = 1 := by
  decide +kernel

end Xu.MatrixExamples
