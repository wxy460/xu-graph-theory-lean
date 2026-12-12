import XuGraph.Chapter02.BasisCertificates

namespace Xu.Figure214
open Matrix Finset

def graph : DGraph (Fin 6) (Fin 9) :=
  ⟨inferInstance,![(0,1),(0,2),(2,3),(2,5),(3,4),(3,5),(5,4),(1,4),(1,3)]⟩

def tree : Fin 5 → Fin 9 := ![0,1,2,3,4]
def extra : Fin 4 → Fin 9 := ![5,6,7,8]

def potentials : Matrix (Fin 5) (Fin 6) ℤ :=
  !![1,0,1,1,1,1;
     1,1,0,0,0,0;
     1,1,1,0,0,1;
     1,1,1,1,1,0;
     1,1,1,1,0,1]

def B : Matrix (Fin 5) (Fin 9) ℤ :=
  !![1,0,0,0,0,0,0,-1,-1;
     0,1,0,0,0,0,0,1,1;
     0,0,1,0,0,-1,1,1,1;
     0,0,0,1,0,1,-1,0,0;
     0,0,0,0,1,0,1,1,0]

def C : Matrix (Fin 4) (Fin 9) ℤ :=
  !![0,0,1,-1,0,1,0,0,0;
     0,0,-1,1,-1,0,1,0,0;
     1,-1,-1,0,-1,0,0,1,0;
     1,-1,-1,0,0,0,0,0,1]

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

def cutInput : Fin 5 → ℤ := ![18,15,7,8,10]
def cutOutput : Fin 9 → ℤ := ![18,15,7,8,10,1,9,14,4]

theorem cut_values : ∀ e, ∑ i, cutInput i * B i e = cutOutput e := by decide +kernel

theorem cut_expansion :
    (fun i => (1 : ℝ) * (cutInput i : ℝ)) ᵥ* realRows B =
      (fun e => (1 : ℝ) * (cutOutput e : ℝ)) :=
  integer_expansion cut_values _

theorem cut_vector : graph.CutVector (fun e => (1 : ℝ) * (cutOutput e : ℝ)) := by
  rw [← cut_expansion,← graph.mem_cutSpace]
  exact bases.1.contains _

def cycleInput : Fin 4 → ℤ := ![0,1,-4,0]
def cycleOutput : Fin 9 → ℤ := ![-4,4,3,1,3,0,1,-4,0]

theorem cycle_values : ∀ e, ∑ i, cycleInput i * C i e = cycleOutput e := by decide +kernel

theorem cycle_expansion :
    (fun i => (1/2 : ℝ) * (cycleInput i : ℝ)) ᵥ* realRows C =
      (fun e => (1/2 : ℝ) * (cycleOutput e : ℝ)) :=
  integer_expansion cycle_values _

theorem cycle_vector : graph.CycleVector (fun e => (1/2 : ℝ) * (cycleOutput e : ℝ)) := by
  rw [← cycle_expansion,← graph.mem_cycleSpace]
  exact bases.2.1.contains _

end Xu.Figure214
