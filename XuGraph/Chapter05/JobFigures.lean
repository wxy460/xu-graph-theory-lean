import XuGraph.Chapter05.JobTables

namespace Xu.Assignment.Jobs
open Finset

def figure518 : Board 6 ℕ :=
  ![![0,0,0,0,0,1],![1,0,1,2,3,2],![2,0,0,1,2,0],
    ![1,0,0,0,1,2],![1,3,0,0,0,0],![0,0,2,0,1,0]]

theorem auxiliary : (∀ i j, figure518 i j =
    if i ≠ j ∧ exampleTable i j ≤ exampleTable j i then exampleTable i j else 0) ∧
    (∀ i j, Arc exampleTable i j ↔ 0 < figure518 i j) := by
  unfold Arc
  decide +kernel

def withCycle : Finset (Edge 6) := {(0,5),(1,4),(2,3),(4,1),(5,2)}

theorem figure519a : Reduced 0 3 withCycle ∧
    (∀ e ∈ withCycle, Arc exampleTable e.1 e.2) ∧
    weight exampleTable withCycle = 10 ∧
    ¬ ∃ p : Order 5, IsDiagonal p ∧ transitions p = withCycle := by
  refine ⟨⟨?_,by decide +kernel,by decide +kernel⟩,?_,by decide +kernel,?_⟩
  · rw [Ports.free]
    have inj : ∀ e ∈ withCycle, ∀ f ∈ withCycle, (e.1 = f.1 ∨ e.2 = f.2) → e = f :=
      by decide +kernel
    exact ⟨fun a i b j e => inj a i b j (.inl e),fun a i b j e => inj a i b j (.inr e)⟩
  · unfold Arc
    decide +kernel
  rintro ⟨p,h,e⟩
  have a := transitions_acyclic h
  rw [e] at a
  have b : (links withCycle).Arc 1 4 := (link_arc _ _).mpr (by decide)
  exact (links withCycle).acyclic_asymm a b ((link_arc _ _).mpr (by decide))

def padded : Board 6 ℤ := fun i j => if i = j then 5 else exampleTable i j

def switched := transform 5 padded

def printed : Label 6 ℤ := ⟨fun _ => 4,![0,1,1,0,0,0]⟩
def corrected : Label 6 ℤ := ⟨fun _ => 4,fun _ => 0⟩

def drawn : Finset (Edge 6) := {(0,5),(1,0),(1,2),(2,3),(3,0),(3,4),(4,0),(5,4)}

theorem figure519b :
    Feasible switched printed ∧
    printed.x 1 + printed.y 2 = 5 ∧ switched 1 2 = 4 ∧
    (allowed switched printed).toFinset = drawn.erase (1,2) ∧
    Feasible switched corrected ∧ (allowed switched corrected).toFinset = drawn ∧
    (∀ e ∈ transitions viaFive, e ∈ drawn) ∧
    (∀ e ∈ transitions viaSix, e ∈ drawn) := by
  unfold Feasible
  decide +kernel

theorem figure519_paths :
    Reduced 1 5 (transitions viaFive) ∧ Reduced 1 4 (transitions viaSix) ∧
    weight switched (transitions viaFive) = 20 ∧ weight switched (transitions viaSix) = 20 ∧
    weight exampleTable (transitions viaFive) = 5 ∧ weight exampleTable (transitions viaSix) = 5 :=
  ⟨reduced example_best.1.1,reduced example_best.2.1.1,by decide +kernel,by decide +kernel,
    (transitions_weight _ example_best.1.1).trans example_best.2.2.2.1,
    (transitions_weight _ example_best.2.1.1).trans example_best.2.2.2.2.1⟩

theorem reduced_bound {M : Finset (Edge 6)} {x y : Fin 6} (h : Reduced x y M) :
    5 ≤ weight padded M ∧ weight switched M ≤ 20 := by
  have a : ∀ i j, 1 ≤ padded i j ∧ switched i j ≤ 4 := by decide +kernel
  have b : (∑ _e ∈ M, (1 : ℤ)) ≤ weight padded M :=
    sum_le_sum fun e _ => (a e.1 e.2).1
  have c : weight switched M ≤ (∑ _e ∈ M, (4 : ℤ)) :=
    sum_le_sum fun e _ => (a e.1 e.2).2
  simpa [sum_const,h.size] using And.intro b c

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem complete_assignment :
    let r := (kuhnMunkres switched).answer
    MinWeight padded r ∧ weight padded r = 8 ∧ r.erase (4,1) = transitions viaSix :=
  ⟨minimum 5 padded,by decide +kernel,by decide +kernel⟩

end Xu.Assignment.Jobs
