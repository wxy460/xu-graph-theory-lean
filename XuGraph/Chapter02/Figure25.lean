import XuGraph.Chapter02.TreeExchange

namespace Xu.Figure25
open Finset

def ends : Fin 9 → Fin 6 × Fin 6 :=
  ![(0,1),(0,3),(2,3),(3,4),(2,5),(2,4),(4,5),(1,5),(1,2)]

def graph : UGraph (Fin 6) (Fin 9) := ⟨inferInstance,fun i => s((ends i).1,(ends i).2)⟩

def tree : Finset (Fin 9) := {0,2,3,4,8}

def side : Fin 9 → Finset (Fin 6) := ![{0},∅,{3,4},{4},{5},∅,∅,∅,{0,1}]

def cut (i : Fin 9) : Finset (Fin 9) :=
  univ.filter fun j => ¬ ((ends j).1 ∈ side i ↔ (ends j).2 ∈ side i)

def circuit : Fin 9 → Finset (Fin 9) :=
  ![∅,{0,1,2,8},∅,∅,∅,{2,3,5},{2,3,4,6},{4,7,8},∅]

theorem crosses (i j : Fin 9) : j ∈ cut i ↔ j ∈ graph.cut (side i) := by
  rw [cut,mem_filter,and_iff_right (mem_univ _),graph.sides
    (show graph.ends j = s((ends j).1,(ends j).2) from rfl)]
  rfl

theorem trace_cut : ∀ i ∈ tree, ∀ j ∈ tree, j ∈ cut i ↔ j = i := by decide +kernel

theorem spanning : graph.SpanningTree tree := by
  apply graph.tree_of_forest_size
  · apply graph.forest_on_iff.mpr
    exact fun i m => ⟨side i,fun j n => (crosses i j).symm.trans (trace_cut i m j n)⟩
  decide +kernel

theorem forest : graph.SpanningForest tree :=
  ⟨spanning.2,(graph.onEdges tree).connected_iff_one.mp spanning.1 |>.trans
    (graph.connected_iff_one.mp (graph.spanning_tree_iff.mp ⟨_,spanning⟩)).symm⟩

theorem bonds (i : Fin 9) (m : i ∈ tree) :
    graph.Bond (cut i) ∧ cut i ⊆ insert i treeᶜ := by
  obtain ⟨B,⟨b,sub⟩,_⟩ := graph.fundamental_bond forest m
  have eq : cut i = B := by
    apply graph.unique_cut_on forest ⟨side i,crosses i⟩ b.1.1
    intro j n
    rw [trace_cut i m j n]
    constructor
    · rintro rfl
      exact graph.bond_insertion forest b sub
    exact fun h => (mem_insert.mp (sub h)).resolve_right fun a => mem_compl.mp a n
  exact eq.symm ▸ (show graph.Bond B ∧ B ⊆ insert i treeᶜ from ⟨b,sub⟩)

theorem cycles (i : Fin 9) (m : i ∉ tree) :
    Chain.CycleEdges graph.step (circuit i) ∧ circuit i ⊆ insert i tree := by
  have parity : ∀ a ∉ tree, ∀ v, graph.degreeOn (circuit a) v % 2 = 0 := by decide +kernel
  have trace : ∀ a ∉ tree, ∀ j ∉ tree, j ∈ circuit a ↔ j = a := by decide +kernel
  obtain ⟨C,⟨c,sub⟩,_⟩ := graph.fundamental_cycle forest m
  have eq : circuit i = C := by
    apply graph.unique_even_on forest.1 (fun v => Nat.even_iff.mpr (parity i m v))
      (graph.cycle_degree c).1
    intro j n
    rw [trace i m j n]
    constructor
    · rintro rfl
      exact graph.cycle_insertion forest.1 c sub
    exact fun h => (mem_insert.mp (sub h)).resolve_right n
  rw [eq]
  exact ⟨c,sub⟩

end Xu.Figure25
