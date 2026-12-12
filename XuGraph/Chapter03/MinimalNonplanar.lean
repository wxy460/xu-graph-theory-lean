import XuGraph.Chapter03.PlanarBlocks
import XuGraph.Chapter03.StraightReduction
import XuGraph.Chapter01.EvenCycles

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E}

theorem proper_misses_edge (i : ∀ x, ∃ e, G.Inc e x) {H : Subgraph G.Inc} (h : H.Proper) :
    ∃ e, e ∉ H.edges := by
  by_contra! m
  rcases h with n|n
  · apply n
    apply eq_univ_of_forall
    intro x
    obtain ⟨e,k⟩ := i x
    exact H.closed (m e) k
  exact n (eq_univ_of_forall m)

theorem minimal_of_edge_deletion (s : G.Simple) (n : G.Nonplanar)
    (i : ∀ x, ∃ e, G.Inc e x) (a : ∀ e, (G.deletedEdge e).Planar) : G.MinimalNonplanar := by
  refine ⟨n,fun H h => ?_⟩
  obtain ⟨e,k⟩ := proper_misses_edge i h
  apply (a e).of_adj (restrict_simple s H) (Function.Embedding.subtype _)
  rintro x y ⟨f,r⟩
  refine ⟨⟨f.val,fun q => k (q ▸ f.property)⟩,?_⟩
  change G.ends f.val = s(x.val,y.val)
  rw [← G.restrict_ends H f,r]
  rfl

theorem minimal_complete_five [Fintype V] [Fintype E] (h : G.Complete) (n : G.order = 5) :
    G.MinimalNonplanar := by
  apply minimal_of_edge_deletion h.1 (nonplanar_complete_five h n)
  · intro x
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
      (show 1 < G.order by omega)
    obtain ⟨y,t⟩ := exists_ne x
    obtain ⟨e,r⟩ := h.2 x y t.symm
    exact ⟨e,by rw [Inc,r];simp⟩
  intro e
  have ne : G.startAt e ≠ G.finishAt e := by
    intro b
    apply h.1.1 e
    rwa [Loop,← G.at_pair,Sym2.mk_isDiag_iff]
  apply StraightPlanar.planar
  apply straight_missing (G.deleted_simple h.1 e) n ne
  rintro ⟨f,r⟩
  exact f.property (h.1.2 (r.trans (G.at_pair e)))

def omitBiclique (e : Fin 3 × Fin 3) : (Fin 3 ⊕ Fin 3) ≃ Fin 6 :=
  (Equiv.sumCongr (Equiv.swap e.1 2) (Equiv.swap e.2 0)).trans finSumFinEquiv

theorem omitBiclique_grid : ∀ (e d : Fin 3 × Fin 3), d ≠ e →
    (Grid.graph Grid.fig32E).Adj (omitBiclique e (.inl d.1)) (omitBiclique e (.inr d.2)) := by
  unfold Adj
  decide +kernel

theorem biclique_deleted (e : Fin 3 × Fin 3) :
    ((biclique (Fin 3)).deletedEdge e).StraightPlanar := by
  apply Grid.fig32Planar.2.of_adj ((biclique _).deleted_simple (biclique_simple _) e)
    (omitBiclique e).toEmbedding
  rintro x y ⟨d,t⟩
  change s(Sum.inl d.val.1,Sum.inr d.val.2) = s(x,y) at t
  have m := omitBiclique_grid e d.val d.property
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact m
  exact (Grid.graph Grid.fig32E).adj_symm m

theorem minimal_biclique_three : (biclique (Fin 3)).MinimalNonplanar := by
  refine minimal_of_edge_deletion (biclique_simple _) nonplanar_biclique_three ?_
    (fun e => (biclique_deleted e).planar)
  rintro (x|y)
  · exact ⟨(x,0),by simp [Inc,biclique,completeBipartite]⟩
  exact ⟨(0,y),by simp [Inc,biclique,completeBipartite]⟩

end Xu.UGraph
