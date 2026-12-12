import XuGraph.Chapter02.BasisCertificates

namespace Xu.BlockOrder
open Matrix Finset

def graph : DGraph (Fin 3) (Fin 3) :=
  ⟨inferInstance,![(0,1),(1,2),(0,2)]⟩

def tree : Fin 2 → Fin 3 := ![0,1]
def extra : Fin 1 → Fin 3 := ![2]

def potentials : Matrix (Fin 2) (Fin 3) ℤ :=
  !![1,0,0;
     1,1,0]

def B : Matrix (Fin 2) (Fin 3) ℤ :=
  !![1,0,1;
     0,1,1]

def C : Matrix (Fin 1) (Fin 3) ℤ :=
  !![-1,-1,1]

set_option maxHeartbeats 1000000 in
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

def printedCycle : Matrix (Fin 1) (Fin 3) ℤ := !![1,-B 0 2,-B 1 2]

def printedCut : Matrix (Fin 2) (Fin 3) ℤ :=
  !![-C 0 0,1,0;-C 0 1,0,1]

theorem fixed_columns : C ≠ printedCycle ∧ B ≠ printedCut ∧
    C = !![-B 0 2,-B 1 2,1] ∧ B = !![1,0,-C 0 0;0,1,-C 0 1] := by
  decide +kernel

theorem reordered : C.submatrix id ![2,0,1] = printedCycle ∧
    B.submatrix id ![2,0,1] = printedCut := by decide +kernel

theorem fail_spaces : ¬ graph.CycleVector ((realRows printedCycle).row 0) ∧
    ¬ graph.CutVector ((realRows printedCut).row 0) := by
  constructor
  · intro m
    have h := (graph.integral_balance (printedCycle 0)).mp m 1
    exact (by decide +kernel : ¬ (∑ e, graph.incidence 1 e * printedCycle 0 e = 0)) h
  intro m
  have h := graph.orthogonal (graph.mem_cutSpace.mpr m) (bases.2.1.row_mem 0)
  norm_num [realRows,printedCut,C,dotProduct,Fin.sum_univ_succ] at h

end Xu.BlockOrder
