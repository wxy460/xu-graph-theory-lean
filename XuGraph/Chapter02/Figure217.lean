import XuGraph.Chapter02.ForestMinors
import XuGraph.Chapter02.Figure214
import XuGraph.Chapter01.MatrixExamples

namespace Xu.Figure217
open Matrix Finset MatrixExamples Figure214

def P : Matrix (Fin 5) (Fin 6) ℤ := potentials.submatrix id ![0,1,4,3,2,5]

theorem entries : six.PotentialRows P B ∧ six.CirculationRows C :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem tree_valid : six.underlying.SpanningTree (univ.image tree) :=
  six.check_spanning entries.1 Figure214.entries.2.1 (by decide +kernel)

theorem bases :
    BasisMatrix (realRows B) six.cutSpace ∧ BasisMatrix (realRows C) six.cycleSpace ∧
    BasisMatrix (stack (realRows B) (realRows C)) ⊤ :=
  six.check_bases entries.1 Figure214.entries.2.1 entries.2 Figure214.entries.2.2.2.1
    (by decide +kernel) (by decide) (by decide)

theorem connected : six.Connected :=
  six.connected_underlying.mpr (six.underlying.spanning_tree_iff.mp ⟨_,tree_valid⟩)

theorem tree_count : six.treeCount = 66 := by
  have eq := (six.cofactor_trees connected 0 0).symm.trans six_cofactor
  exact_mod_cast eq

def K := six.incidence.submatrix ![0,1,2,3,4] id

theorem reduced_gram :
    K * Kᵀ =
      !![2,-1,0,0,-1;
         -1,3,-1,-1,0;
         0,-1,3,-1,0;
         0,-1,-1,4,-1;
         -1,0,0,-1,3] := by
  apply Matrix.ext
  decide +kernel

theorem reduced_count :
    (six.deleteRow 5 * (six.deleteRow 5)ᵀ).det = 66 := by
  rw [six.matrix_tree_int connected,tree_count]
  norm_num

theorem bond_gram :
    B * Bᵀ =
    !![3,-2,-2,0,-1;
       -2,3,2,0,1;
       -2,2,5,-2,2;
       0,0,-2,3,-1;
       -1,1,2,-1,3] := by
  apply Matrix.ext
  decide +kernel

theorem cycle_gram :
    C * Cᵀ =
    !![3,-2,-1,-1;
       -2,4,2,1;
       -1,2,5,3;
       -1,1,3,4] := by
  apply Matrix.ext
  decide +kernel

set_option maxHeartbeats 900000 in
theorem determinants : (B * Bᵀ).det = 66 ∧ (C * Cᵀ).det = 66 := by
  rw [bond_gram,cycle_gram]
  simp only [det_succ_row_zero (n := 4),det_succ_row_zero (n := 3),det_fin_three,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide +kernel

end Xu.Figure217
