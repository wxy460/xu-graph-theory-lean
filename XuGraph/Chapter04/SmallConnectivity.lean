import XuGraph.Chapter04.Whitney
import XuGraph.Chapter02.BondSides
import XuGraph.Chapter03.OuterHamilton
import XuGraph.Chapter03.NeighborCycles

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {k : ℕ}

theorem DGraph.one_connected (D : DGraph V E) [Fintype V] [Nontrivial V] :
    D.KConnected 1 ↔ D.Strong := by
  refine ⟨fun h => D.k_strong h Nat.one_pos,fun c => ?_⟩
  apply D.k_connected_iff.mpr
  have := Fintype.one_lt_card (α := V)
  refine ⟨by unfold DGraph.order;omega,?_⟩
  intro S m x _ y _
  obtain rfl := card_eq_zero.mp (by omega : S.card = 0)
  exact Chain.avoid_empty.mpr (c x y)

namespace UGraph
variable (G : UGraph V E) {S : Set V}

theorem symmetric_strong : G.symmetric.Strong ↔ G.Connected := by
  unfold DGraph.Strong DGraph.Reaches Connected
  rw [show G.symmetric.Arc = G.Adj from funext fun _ => funext fun _ => propext G.paired_arc]

theorem joined_avoiding (T : Finset V) : G.Joined (T : Set V)ᶜ ↔
    ∀ x ∉ T, ∀ y ∉ T, Chain.Avoiding G.step T x y := by
  constructor
  · intro h x i y j
    refine h (Chain.Avoiding G.step T x) ?_ x i y j .refl
    intro u m v n a
    exact ⟨fun t => t.tail ⟨m,n,a⟩,fun t => t.tail ⟨n,m,G.adj_symm a⟩⟩
  intro h P a x i y j b
  have q := h x i y j
  clear j
  induction q with
  | refl => exact b
  | tail _ m ih => exact (a _ m.1 _ m.2.1 m.2.2).mp ih

variable [Fintype V]

theorem k_joined : G.KConnected k ↔ k ≤ G.order - 1 ∧
    ∀ T : Finset V, T.card < k → G.Joined (T : Set V)ᶜ := by
  simp_rw [G.joined_avoiding]
  exact Chain.after_deletion

theorem one_connected [Nontrivial V] : G.KConnected 1 ↔ G.Connected := by
  rw [KConnected,← G.symmetric_vertex,← DGraph.KConnected,G.symmetric.one_connected,G.symmetric_strong]

theorem k_connected (h : G.KConnected k) (p : 0 < k) : G.Connected := by
  rw [← G.symmetric_strong]
  apply G.symmetric.k_strong _ p
  rw [DGraph.KConnected,G.symmetric_vertex]
  exact h

theorem two_connected : G.KConnected 2 ↔ 3 ≤ G.order ∧ G.Block := by
  rw [G.k_joined]
  haveI := G.vertices
  have cp (v : V) : Set.univ \ {v} = ({v}ᶜ : Set V) := by ext; simp
  constructor
  · rintro ⟨b,h⟩
    refine ⟨by omega,Robust.block ⟨Set.univ_nonempty,?_,fun v => ?_⟩⟩
    · simpa using h ∅ (by simp)
    simpa [cp] using h {v} (by simp)
  rintro ⟨b,g⟩
  refine ⟨by omega,fun S m => ?_⟩
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with a|a
  · rw [card_eq_zero.mp a]
    simpa using g.robust.2.1
  obtain ⟨v,rfl⟩ := card_eq_one.mp a
  simpa [cp] using g.robust.2.2 v

theorem three_connected : G.KConnected 3 ↔ G.ThreeConnected := by
  constructor
  · intro h
    have a := G.k_joined.mp h
    refine ⟨by omega,G.k_connected h (by decide),fun v => ?_,fun x y => ?_⟩
    · simpa using a.2 {v} (by simp)
    simpa using a.2 {x,y} (lt_of_le_of_lt card_le_two (by decide))
  rintro ⟨b,c,t,u⟩
  refine G.k_joined.mpr ⟨by omega,fun S m => ?_⟩
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with a|a|a
  · rw [G.joined_avoiding,card_eq_zero.mp a]
    exact fun x _ y _ => Chain.avoid_empty.mpr (c x y)
  · obtain ⟨v,rfl⟩ := card_eq_one.mp a
    simpa using t v
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp a
  simpa using u x y

variable [Fintype E]

omit [Fintype V] in
theorem edge_le (a : S.Nonempty) (b : Sᶜ.Nonempty) :
    G.edgeConnectivity ≤ (G.cutFin S).card := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  rw [← G.symmetric_edge,← G.symmetric_cut]
  exact G.symmetric.edge_le i (show y ∉ S from j)

omit [Fintype V] in
theorem one_edge [Nontrivial V] : G.KEdgeConnected 1 ↔ G.Connected := by
  rw [KEdgeConnected,← G.symmetric_edge,← DGraph.KEdgeConnected,
    ← G.symmetric.strong_iff_edge_one,G.symmetric_strong]

omit [Fintype V] in
theorem lambda_bond (c : G.Connected) (a : G.LambdaCut S) : G.Bond (G.cutFin S) := by
  obtain ⟨e,m⟩ := G.connected_iff_cut.mp c S a.1 a.2.1
  refine ⟨⟨⟨S,fun _ => G.mem_cutFin⟩,e,G.mem_cutFin.mpr m⟩,?_⟩
  rintro C sub ⟨⟨T,t⟩,f,i⟩
  obtain ⟨x,u,y,v,_⟩ := (t f).mp i
  have r : C = G.cutFin T := by ext;rw [t,G.mem_cutFin]
  apply eq_of_subset_of_card_le sub
  rw [a.2.2,r]
  exact G.edge_le ⟨x,u⟩ ⟨y,v⟩

omit [Fintype V] in
theorem lambda_sides (c : G.Connected) (a : G.LambdaCut S) :
    (G.restrict (Subgraph.induced G.Inc S a.1)).Connected ∧
    (G.restrict (Subgraph.induced G.Inc Sᶜ a.2.1)).Connected :=
  (G.minimal_cut_iff c a.1 a.2.1).mp (G.lambda_bond c a)

end UGraph
end Xu
