import XuGraph.Chapter02.BasisCertificates

namespace Xu.VectorExercise
open Matrix Finset

def graph : DGraph (Fin 7) (Fin 12) :=
  ⟨inferInstance,![(4,1),(1,3),(3,2),(6,2),(3,6),(4,5),(1,0),(3,0),(0,2),(4,3),(3,5),(5,6)]⟩

def tree : Fin 6 → Fin 12 := ![6,7,8,9,10,11]
def extra : Fin 6 → Fin 12 := ![0,1,2,3,4,5]

def potentials : Matrix (Fin 6) (Fin 7) ℤ :=
  !![0,1,0,0,0,0,0;
     0,0,0,1,1,1,1;
     1,1,0,1,1,1,1;
     0,0,0,0,1,0,0;
     1,1,1,1,1,0,0;
     1,1,1,1,1,1,0]

def B : Matrix (Fin 6) (Fin 12) ℤ :=
  !![-1,1,0,0,0,0,1,0,0,0,0,0;
     1,-1,1,1,0,0,0,1,0,0,0,0;
     0,0,1,1,0,0,0,0,1,0,0,0;
     1,0,0,0,0,1,0,0,0,1,0,0;
     0,0,0,-1,1,1,0,0,0,0,1,0;
     0,0,0,-1,1,0,0,0,0,0,0,1]

def C : Matrix (Fin 6) (Fin 12) ℤ :=
  !![1,0,0,0,0,0,1,-1,0,-1,0,0;
     0,1,0,0,0,0,-1,1,0,0,0,0;
     0,0,1,0,0,0,0,-1,-1,0,0,0;
     0,0,0,1,0,0,0,-1,-1,0,1,1;
     0,0,0,0,1,0,0,0,0,0,-1,-1;
     0,0,0,0,0,1,0,0,0,-1,-1,0]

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

def cutInput : Fin 6 → ℤ := ![4,2,-3,1,1,-2]
def cutOutput : Fin 12 → ℤ := ![-1,2,-1,0,-1,2,4,2,-3,1,1,-2]

theorem cut_values : ∀ e, ∑ i, cutInput i * B i e = cutOutput e := by decide +kernel

theorem cut_expansion :
    (fun i => (1 : ℝ) * (cutInput i : ℝ)) ᵥ* realRows B =
      (fun e => (1 : ℝ) * (cutOutput e : ℝ)) :=
  integer_expansion cut_values _

theorem cut_vector : graph.CutVector (fun e => (1 : ℝ) * (cutOutput e : ℝ)) := by
  rw [← cut_expansion,← graph.mem_cutSpace]
  exact bases.1.contains _

def cycleInput : Fin 6 → ℤ := ![8,4,1,6,-5,4]
def cycleOutput : Fin 12 → ℤ := ![8,4,1,6,-5,4,4,-11,-7,-12,7,11]

theorem cycle_values : ∀ e, ∑ i, cycleInput i * C i e = cycleOutput e := by decide +kernel

theorem cycle_expansion :
    (fun i => (1 : ℝ) * (cycleInput i : ℝ)) ᵥ* realRows C =
      (fun e => (1 : ℝ) * (cycleOutput e : ℝ)) :=
  integer_expansion cycle_values _

theorem cycle_vector : graph.CycleVector (fun e => (1 : ℝ) * (cycleOutput e : ℝ)) := by
  rw [← cycle_expansion,← graph.mem_cycleSpace]
  exact bases.2.1.contains _

end Xu.VectorExercise
