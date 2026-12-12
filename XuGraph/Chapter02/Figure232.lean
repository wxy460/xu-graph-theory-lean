import XuGraph.Chapter02.Kirchhoff

namespace Xu.Figure232
open Matrix Finset

def graph : DGraph (Fin 4) (Fin 5) :=
  ⟨inferInstance,![(0,1),(2,1),(3,0),(3,1),(2,3)]⟩

namespace Book

def tree : Fin 3 → Fin 5 := ![2,3,4]
def extra : Fin 2 → Fin 5 := ![0,1]

def potentials : Matrix (Fin 3) (Fin 4) ℤ :=
  !![-1,0,0,0; 1,0,1,1; 0,0,1,0]

def B : Matrix (Fin 3) (Fin 5) ℤ :=
  !![-1,0,1,0,0; 1,1,0,1,0; 0,1,0,0,1]

def C : Matrix (Fin 2) (Fin 5) ℤ :=
  !![1,0,1,-1,0; 0,1,0,-1,-1]

theorem entries :
    graph.PotentialRows potentials B ∧ StandardColumns B tree ∧
    graph.CirculationRows C ∧ StandardColumns C extra ∧
    univ.image extra = (univ.image tree)ᶜ := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem spanning : graph.underlying.SpanningTree (univ.image tree) :=
  graph.check_spanning entries.1 entries.2.1 (by decide +kernel)

theorem bases :
    BasisMatrix (realRows B) graph.cutSpace ∧ BasisMatrix (realRows C) graph.cycleSpace ∧
    BasisMatrix (stack (realRows B) (realRows C)) ⊤ :=
  graph.check_bases entries.1 entries.2.1 entries.2.2.1 entries.2.2.2.1
    (by decide +kernel) (by decide) (by decide)

theorem current_law (w : Fin 5 → ℝ) :
    graph.KCL w ↔ ![-w 0 + w 2, w 0 + w 1 + w 3, w 1 + w 4] = 0 := by
  rw [graph.kcl_basis bases.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,B]
  all_goals rfl

theorem voltage_law (u : Fin 5 → ℝ) :
    graph.KVL u ↔ ![u 0 + u 2 - u 3, u 1 - u 3 - u 4] = 0 := by
  rw [graph.kvl_basis bases.2.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,C]
  all_goals rfl

theorem current_solution (w : Fin 5 → ℝ) :
    graph.KCL w ↔ ![w 0, w 1, w 0, -w 0 - w 1, -w 1] = w := by
  rw [graph.kcl_vector,← graph.mem_cycleSpace,
    DGraph.coordinate_solution bases.2.1 entries.2.2.2.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,C,extra]

theorem voltage_solution (u : Fin 5 → ℝ) :
    graph.KVL u ↔ ![-u 2 + u 3, u 3 + u 4, u 2, u 3, u 4] = u := by
  rw [graph.kvl_vector,← graph.mem_cutSpace,
    DGraph.coordinate_solution bases.1 entries.2.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,B,tree]

end Book

namespace Exercise

def tree : Fin 3 → Fin 5 := ![0,1,3]
def extra : Fin 2 → Fin 5 := ![2,4]

def potentials : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1,0,0,0; 0,0,1,0; 0,0,0,1]

def B : Matrix (Fin 3) (Fin 5) ℤ :=
  !![1,0,-1,0,0; 0,1,0,0,1; 0,0,1,1,-1]

def C : Matrix (Fin 2) (Fin 5) ℤ :=
  !![1,0,1,-1,0; 0,-1,0,1,1]

theorem entries :
    graph.PotentialRows potentials B ∧ StandardColumns B tree ∧
    graph.CirculationRows C ∧ StandardColumns C extra ∧
    univ.image extra = (univ.image tree)ᶜ := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem spanning : graph.underlying.SpanningTree (univ.image tree) :=
  graph.check_spanning entries.1 entries.2.1 (by decide +kernel)

theorem bases :
    BasisMatrix (realRows B) graph.cutSpace ∧ BasisMatrix (realRows C) graph.cycleSpace ∧
    BasisMatrix (stack (realRows B) (realRows C)) ⊤ :=
  graph.check_bases entries.1 entries.2.1 entries.2.2.1 entries.2.2.2.1
    (by decide +kernel) (by decide) (by decide)

theorem current_law (w : Fin 5 → ℝ) :
    graph.KCL w ↔ ![w 0 - w 2, w 1 + w 4, w 2 + w 3 - w 4] = 0 := by
  rw [graph.kcl_basis bases.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,B]
  all_goals rfl

theorem voltage_law (u : Fin 5 → ℝ) :
    graph.KVL u ↔ ![u 0 + u 2 - u 3, -u 1 + u 3 + u 4] = 0 := by
  rw [graph.kvl_basis bases.2.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,C]
  all_goals rfl

theorem current_solution (w : Fin 5 → ℝ) :
    graph.KCL w ↔ ![w 2, -w 4, w 2, w 4 - w 2, w 4] = w := by
  rw [graph.kcl_vector,← graph.mem_cycleSpace,
    DGraph.coordinate_solution bases.2.1 entries.2.2.2.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,C,extra]
  exact add_comm _ _

theorem voltage_solution (u : Fin 5 → ℝ) :
    graph.KVL u ↔ ![u 0, u 1, u 3 - u 0, u 3, u 1 - u 3] = u := by
  rw [graph.kvl_vector,← graph.mem_cutSpace,
    DGraph.coordinate_solution bases.1 entries.2.1]
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,realRows,B,tree]
  exact add_comm _ _

end Exercise

theorem connected : graph.underlying.Connected :=
  graph.underlying.spanning_tree_iff.mp ⟨_, Book.spanning⟩

theorem same_solutions (w u : Fin 5 → ℝ) :
    ((realRows Book.B *ᵥ w = 0 ↔ realRows Exercise.B *ᵥ w = 0) ∧
     (realRows Book.C *ᵥ u = 0 ↔ realRows Exercise.C *ᵥ u = 0)) :=
  ⟨(graph.kcl_basis Book.bases.1 w).symm.trans (graph.kcl_basis Exercise.bases.1 w),
   (graph.kvl_basis Book.bases.2.1 u).symm.trans (graph.kvl_basis Exercise.bases.2.1 u)⟩

end Xu.Figure232
