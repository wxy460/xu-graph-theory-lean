import XuGraph.Chapter04.AdjacentPaths
import XuGraph.Chapter03.PlanarBounds

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {x y : V} {k : ℕ}

namespace Chain
variable {R : E → V → V → Prop}

theorem InnerFamily.paths {ends : E → Sym2 V} (ok : Compatible R ends)
    {L : List (Chain R x y)} (h : InnerFamily L) : InnerPaths R x y L.length :=
  ⟨L,rfl,h.nodup,h.apart,fun p i => p.simple_path ok (h.simple p i)⟩

theorem by_zeta [Fintype V] (b : k ≤ Fintype.card V - 1)
    (h : ∀ x y, x ≠ y → k ≤ zeta R x y) : k ≤ connectivity R := by
  refine connectivity_iff.mpr ⟨b,?_⟩
  rintro S ⟨x,y,s⟩
  exact (h x y s.distinct).trans ((weak_vertex ⟨S,s⟩).trans s.lower)

end Chain

namespace DGraph
variable (D : DGraph V E) [Fintype V] [Fintype E]

theorem vertex_criterion (b : k ≤ D.order - 1) : D.KConnected k ↔
    ∀ x y, x ≠ y → k ≤ Chain.zeta D.step x y := by
  refine ⟨fun h x y d => ?_,Chain.by_zeta b⟩
  obtain ⟨L,rfl,g⟩ := D.k_family d h
  exact (g.paths D.compatible).le_zeta (Chain.directed_determined D)

theorem vertex_edge : D.vertexConnectivity ≤ D.edgeConnectivity := by
  cases subsingleton_or_nontrivial V with
  | inl t =>
    have s := Fintype.card_le_one_iff_subsingleton.mpr t
    exact (Chain.connectivity_bound D.step).trans (by omega)
  | inr t =>
    apply D.edge_paths.mpr
    intro x y d
    obtain ⟨L,l,h⟩ := D.k_family d (k := D.vertexConnectivity) (le_refl _)
    exact ⟨L,l,D.family_edges h,fun p i => p.simple_path D.compatible (h.simple p i)⟩

theorem whitney [DecidableEq V] : D.vertexConnectivity ≤ D.edgeConnectivity ∧
    D.edgeConnectivity ≤ D.minDegree := ⟨D.vertex_edge,D.edge_minDegree⟩

end DGraph

namespace UGraph
variable (G : UGraph V E) [Fintype V] [Fintype E]

def vertexConnectivity := Chain.connectivity G.step
def KConnected (k : ℕ) := k ≤ G.vertexConnectivity
def edgeConnectivity := sInf {j | ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.cutFin S).card = j}
def KEdgeConnected (k : ℕ) := k ≤ G.edgeConnectivity
def KSeparator (S : Finset V) := G.Connected ∧ Chain.Disconnects G.step S ∧ S.card = G.vertexConnectivity
def LambdaCut (S : Set V) := S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.cutFin S).card = G.edgeConnectivity

omit [Fintype E] in
theorem symmetric_vertex : G.symmetric.vertexConnectivity = G.vertexConnectivity := by
  unfold DGraph.vertexConnectivity vertexConnectivity Chain.connectivity Chain.Disconnects
  simp_rw [G.separator_transfer]

omit [Fintype V] in
theorem symmetric_edge : G.symmetric.edgeConnectivity = G.edgeConnectivity := by
  unfold DGraph.edgeConnectivity edgeConnectivity DGraph.DirectedCut
  simp_rw [G.symmetric_cut,and_assoc]

theorem k_family (d : x ≠ y) (h : G.KConnected k) :
    ∃ L : List (G.Walk x y), L.length = k ∧ Chain.InnerFamily L := by
  apply G.symmetric.map_family d _ (fun _ _ m => G.paired_arc.mp m)
  rw [DGraph.KConnected,G.symmetric_vertex]
  exact h

theorem vertex_criterion (b : k ≤ G.order - 1) : G.KConnected k ↔
    ∀ x y, x ≠ y → k ≤ Chain.zeta G.step x y := by
  refine ⟨fun h x y d => ?_,Chain.by_zeta b⟩
  obtain ⟨L,rfl,g⟩ := G.k_family d h
  exact (g.paths (ends := G.ends) (fun _ _ _ i => i)).le_zeta (Chain.undirected_determined G)

theorem edge_criterion [Nontrivial V] : G.KEdgeConnected k ↔
    ∀ x y, x ≠ y → k ≤ Chain.eta G.step x y := by
  rw [KEdgeConnected,← G.symmetric_edge,← DGraph.KEdgeConnected,G.symmetric.edge_criterion]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun d => by rw [G.symmetric_eta d]

variable [DecidableEq V]

omit [Fintype V] in
theorem symmetric_degrees (x : V) : G.symmetric.outDegree x = G.degree x ∧
    G.symmetric.inDegree x = G.degree x := by
  unfold DGraph.outDegree DGraph.inDegree degree
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  constructor <;> apply sum_congr rfl <;> intro e _ <;>
    rw [Fintype.sum_bool] <;>
    simp [DGraph.tail,DGraph.head,symmetric,add_comm] <;>
    conv_rhs => rw [← (G.ends e).out_eq]
  all_goals rfl

theorem symmetric_min : G.symmetric.minDegree = G.minDegree := by
  have a : G.symmetric.outDegree = G.degree := funext fun x => (G.symmetric_degrees x).1
  have b : G.symmetric.inDegree = G.degree := funext fun x => (G.symmetric_degrees x).2
  unfold DGraph.minDegree DGraph.minOut DGraph.minIn minDegree
  rw [a,b,min_self]

theorem whitney_bounds : G.vertexConnectivity ≤ G.edgeConnectivity ∧ G.edgeConnectivity ≤ G.minDegree := by
  rw [← G.symmetric_vertex,← G.symmetric_edge,← G.symmetric_min]
  exact G.symmetric.whitney

theorem planar_whitney (p : G.Planar) (s : G.Simple) :
    G.vertexConnectivity ≤ G.edgeConnectivity ∧ G.edgeConnectivity ≤ 5 :=
  ⟨G.whitney_bounds.1,G.whitney_bounds.2.trans (p.min_degree s)⟩

end UGraph
end
end Xu
