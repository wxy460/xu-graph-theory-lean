import XuGraph.Chapter02.Unimodular
import XuGraph.Chapter02.TreeExchange

namespace Xu
open Finset Matrix
variable {V E I : Type*}

namespace UGraph
variable (G : UGraph V E) [Fintype E] {S : Finset E}

noncomputable def spanningTrees : Finset (Finset E) := by
  classical
  exact univ.filter G.SpanningTree

noncomputable def spanningForests : Finset (Finset E) := by
  classical
  exact univ.filter G.SpanningForest

noncomputable def treeCount := G.spanningTrees.card

theorem trees_mem : S ∈ G.spanningTrees ↔ G.SpanningTree S := by simp [spanningTrees]

theorem forests_mem : S ∈ G.spanningForests ↔ G.SpanningForest S := by simp [spanningForests]

theorem treeCount_pos : 0 < G.treeCount ↔ G.Connected := by
  simp only [treeCount,card_pos,Finset.Nonempty,trees_mem,spanning_tree_iff]

theorem tree_as_forest (t : G.SpanningTree S) : G.SpanningForest S :=
  ⟨t.2,((G.onEdges S).connected_iff_one.mp t.1).trans
    (G.connected_iff_one.mp (G.spanning_tree_iff.mp ⟨_,t⟩)).symm⟩

theorem trees_eq_forests (h : G.Connected) : G.spanningTrees = G.spanningForests := by
  ext S
  rw [trees_mem,forests_mem]
  exact ⟨G.tree_as_forest,fun a => G.tree_of_spanning_forest a h⟩

variable [Fintype V]

omit [Fintype E] in
theorem spanning_by_size (n : S.card + G.components = G.order) :
    G.SpanningForest S ↔ (G.onEdges S).Forest := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have v := (G.onEdges S).forest_size.mp h
  rw [size,Fintype.card_coe] at v
  exact Nat.add_left_cancel (v.trans n.symm)

omit [Fintype E] in
theorem spanning_by_meeting (n : S.card + G.components = G.order) :
    G.SpanningForest S ↔ G.MeetsCuts S := by
  rw [← G.same_components]
  refine ⟨And.right,fun h => ⟨(G.onEdges S).forest_size.mpr ?_,h⟩⟩
  rwa [size,Fintype.card_coe,h]

omit [Fintype V] in
theorem meets_bonds [DecidableEq E] :
    G.MeetsCuts S ↔ ∀ B ⊆ Sᶜ, ¬ G.Bond B := by
  constructor
  · rintro h B sub ⟨⟨⟨T,eq⟩,e,b⟩,_⟩
    obtain ⟨a,m,c⟩ := h T ⟨e,(eq _).mp b⟩
    exact mem_compl.mp (sub ((eq _).mpr c)) m
  intro h T m
  obtain ⟨e,c⟩ := m
  obtain ⟨B,sub,b⟩ := G.cut_has_bond (B := G.cutFin T)
    ⟨⟨T,fun _ => G.mem_cutFin⟩,e,G.mem_cutFin.mpr c⟩
  by_contra! no
  exact h B (fun i a => mem_compl.mpr fun j => no i j (G.mem_cutFin.mp (sub a))) b

end UGraph

namespace DGraph
variable (D : DGraph V E) [Fintype E]

noncomputable def treeCount := D.underlying.treeCount

variable [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {A : Matrix I E ℝ} {S : Finset E}

omit [DecidableEq E] [DecidableEq I] in
theorem cut_minor (a : BasisMatrix A D.cutSpace) (n : S.card = Fintype.card I) :
    LinearIndependent ℝ (columnsOn A S).col ↔ D.underlying.SpanningForest S := by
  rw [D.cut_columns a]
  apply (D.underlying.spanning_by_size _).symm
  obtain ⟨F,h⟩ := D.underlying.spanning_forest_exists
  rw [n,a.index_card,← a.2,← rank_eq_finrank_span_row,← D.spanning_rank a h]
  exact D.underlying.spanning_size h

omit [DecidableEq I] in
theorem cycle_minor (a : BasisMatrix A D.cycleSpace) (n : S.card = Fintype.card I) :
    LinearIndependent ℝ (columnsOn A S).col ↔ D.underlying.SpanningForest Sᶜ := by
  rw [D.cycle_columns a, D.underlying.spanning_by_meeting, D.underlying.meets_bonds,compl_compl]
  obtain ⟨F,h⟩ := D.underlying.spanning_forest_exists
  have c := D.underlying.spanning_size h
  rw [D.component_count_underlying] at c
  change F.card + D.components = D.order at c
  rw [card_compl,n,a.index_card,D.cycle_dimension,D.component_count_underlying]
  change Fintype.card E - (Fintype.card E + D.components - D.order) + D.components = D.order
  have := card_le_univ F
  omega

theorem cut_gram (a : BasisMatrix A D.cutSpace) (h : Unimodular A) :
    (A * Aᵀ).det = (D.underlying.spanningForests.card : ℝ) := by
  classical
  rw [gram_count (a.row_iff.mp h)]
  congr 2
  ext S
  rw [mem_filter,mem_powersetCard, D.underlying.forests_mem]
  refine ⟨fun m => (D.cut_minor a m.1.2).mp m.2,fun m => ?_⟩
  have n := D.spanning_rank a m
  rw [rank_eq_finrank_span_row,a.2,← a.index_card] at n
  exact ⟨⟨subset_univ _,n⟩,(D.cut_minor a n).mpr m⟩

theorem cycle_gram (a : BasisMatrix A D.cycleSpace) (h : Unimodular A) :
    (A * Aᵀ).det = (D.underlying.spanningForests.card : ℝ) := by
  classical
  rw [gram_count (a.row_iff.mp h)]
  congr 1
  apply card_bij (fun S _ => Sᶜ)
  · intro S m
    obtain ⟨s,i⟩ := mem_filter.mp m
    exact D.underlying.forests_mem.mpr ((D.cycle_minor a (mem_powersetCard.mp s).2).mp i)
  · exact fun _ _ _ _ e => compl_injective e
  intro F m
  have t := D.underlying.forests_mem.mp m
  have c := D.underlying.spanning_size t
  rw [D.component_count_underlying] at c
  change F.card + D.components = D.order at c
  have eq : (Fᶜ : Finset E).card = Fintype.card I := by
    rw [a.index_card,D.cycle_dimension,card_compl]
    change Fintype.card E - F.card = Fintype.card E + D.components - D.order
    omega
  exact ⟨Fᶜ,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,eq⟩,
    (D.cycle_minor a eq).mpr (by rwa [compl_compl])⟩,compl_compl F⟩

theorem tree_gram {J : Type*} [Fintype J] [DecidableEq J] {B : Matrix J E ℝ}
    (c : D.Connected) (a : BasisMatrix A D.cutSpace) (u : Unimodular A)
    (b : BasisMatrix B D.cycleSpace) (v : Unimodular B) :
    (A * Aᵀ).det = (D.treeCount : ℝ) ∧ (B * Bᵀ).det = (D.treeCount : ℝ) := by
  rw [D.cut_gram a u,D.cycle_gram b v,treeCount,UGraph.treeCount,
    D.underlying.trees_eq_forests (D.connected_underlying.mp c)]
  exact ⟨rfl,rfl⟩

end DGraph
end Xu
