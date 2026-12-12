import XuGraph.Chapter02.Figure214

namespace Xu.Figure28

def graph : DGraph (Fin 6) (Fin 12) :=
  ⟨inferInstance,![(0,1),(0,3),(1,2),(1,3),(1,4),(2,3),(2,5),(3,0),(3,4),(3,5),(4,2),(5,3)]⟩

def weight : Fin 12 → ℕ := ![1,7,2,5,7,2,5,8,1,4,3,9]

def W : Matrix (Fin 6) (Fin 6) ℕ :=
  !![0,1,0,7,0,0;
     0,0,2,5,7,0;
     0,0,0,2,0,5;
     8,0,0,0,1,4;
     0,0,3,0,0,0;
     0,0,0,9,0,0]

theorem weighted : graph.weightMatrix weight = W := by decide +kernel

end Xu.Figure28

namespace Xu.Figure214
open Matrix Finset

def circuit : graph.underlying.Walk 0 0 :=
  .cons 0 rfl (.cons 7 rfl (.cons 4 Sym2.eq_swap
    (.cons 2 Sym2.eq_swap (.cons 1 Sym2.eq_swap (.nil _)))))

def around : Fin 9 → ℤ := ![1,-1,-1,0,-1,0,0,1,0]

theorem traversal : circuit.IsCycle ∧ graph.signedWalk circuit = fun e => (around e : ℝ) := by
  constructor
  · unfold Chain.IsCycle Chain.Trail
    decide +kernel
  funext e
  fin_cases e <;> norm_num [circuit,DGraph.signedWalk,DGraph.tail,graph,Pi.single_apply,around] <;>
    simp +decide

theorem signed_vector : graph.CycleVector (fun e => (around e : ℝ)) := by
  rw [← traversal.2,← graph.mem_cycleSpace]
  exact graph.closed_vector circuit

def potential : Fin 6 → ℤ := ![32,14,17,10,0,9]

theorem potential_values : ∀ e, potential (graph.tail e) - potential (graph.head e) = cutOutput e :=
  by decide +kernel

theorem voltage : graph.potentialDiff (fun x => (potential x : ℝ)) = fun e => (cutOutput e : ℝ) := by
  funext e
  simp [DGraph.potentialDiff,← potential_values e]

def bond : Finset (Fin 9) := {0,7,8}

def signedBond : Fin 9 → ℤ := ![-1,0,0,0,0,0,0,1,1]

theorem bond_values : graph.cutSign {1} = fun e => (signedBond e : ℝ) := by
  rw [← graph.cut_potential]
  funext e
  fin_cases e <;> norm_num [DGraph.potentialDiff,DGraph.sidePotential,graph,
    DGraph.tail,DGraph.head,signedBond] <;> simp +decide

theorem fundamental : graph.underlying.Bond bond := by
  have h := spanning
  let G := graph.underlying
  let F := univ.image tree
  have s : G.SpanningForest F := ⟨h.2,((G.onEdges F).connected_iff_one.mp h.1).trans
    (G.connected_iff_one.mp (G.spanning_tree_iff.mp ⟨_,h⟩)).symm⟩
  have cut : G.CutEdges bond := by
    refine ⟨{1},fun e => ?_⟩
    rw [G.sides (show G.ends e = s(graph.tail e,graph.head e) from rfl)]
    exact (by decide +kernel : ∀ i, i ∈ bond ↔
      ¬(graph.tail i ∈ ({1} : Set (Fin 6)) ↔ graph.head i ∈ ({1} : Set (Fin 6)))) e
  have m : 0 ∈ F := by decide +kernel
  obtain ⟨B,⟨b,r⟩,_⟩ := G.fundamental_bond s m
  have k := G.bond_insertion s b r
  have agree (e) (n : e ∈ F) : e ∈ B ↔ e ∈ bond := by
    rw [(by decide +kernel : ∀ i ∈ univ.image tree, i ∈ bond ↔ i = 0) e n]
    refine ⟨fun u => (mem_insert.mp (r u)).resolve_right (fun a => mem_compl.mp a n),?_⟩
    rintro rfl
    exact k
  exact G.unique_cut_on s b.1.1 cut agree ▸ b

end Xu.Figure214
