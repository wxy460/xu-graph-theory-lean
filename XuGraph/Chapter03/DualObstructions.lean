import XuGraph.Chapter03.BinaryRank
import XuGraph.Chapter03.ChartrandHarary

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E}

theorem HasDual.girth_bound [Fintype V] [Fintype E] (d : G.HasDual) (k : G.order ≤ G.size)
    {g : ℕ} (h : ∀ C, Chain.CycleEdges G.step C → g ≤ C.card) :
    (G.size + G.components + 1 - G.order) * g ≤ G.size * 2 := by
  classical
  obtain ⟨I,b,a⟩ := d.thin
  have t := b.size
  have p := G.components_pos
  rw [show G.size + G.components + 1 - G.order = I.card + 1 by omega]
  exact b.count_bound a h (card_pos.mp (by omega))

theorem no_dual_complete_five : ¬ (Grid.graph Grid.k5E).HasDual := by
  intro d
  have b := d.girth_bound (by decide) (fun _ h => simple_cycle_length Grid.k5_complete.1 h)
  have p := (Grid.graph Grid.k5E).components_pos
  rw [show (Grid.graph Grid.k5E).order = 5 by decide,
    show (Grid.graph Grid.k5E).size = 10 by decide] at b
  omega

theorem bipartite_cycle_length (s : G.Simple) (b : G.Bipartite)
    {C : Finset E} (c : Chain.CycleEdges G.step C) : 4 ≤ C.card := by
  classical
  obtain ⟨x,p,h,m⟩ := c
  have d : C = p.edges.toFinset := by ext i;rw [List.mem_toFinset,m]
  rw [d,List.toFinset_card_of_nodup h.2.2]
  change 4 ≤ p.length
  have lo := G.simple_cycle_lower s p h
  have miss : ¬Odd p.length := fun odd => G.no_odd_of_bipartite b ⟨x,p,h,odd⟩
  rw [Nat.odd_iff] at miss
  omega

theorem no_dual_biclique_three : ¬ (biclique (Fin 3)).HasDual := by
  intro d
  have b := d.girth_bound (by decide)
    (fun _ h => bipartite_cycle_length (biclique_simple _) (biclique_coloring _) h)
  have p := (biclique (Fin 3)).components_pos
  rw [show (biclique (Fin 3)).order = 6 by decide,
    show (biclique (Fin 3)).size = 9 by decide] at b
  omega

variable [Finite V] [Finite E]

theorem HasDual.no_wagner (d : G.HasDual) : G.NoWagner :=
  ⟨fun m => no_dual_complete_five (MinorOf.has_dual m d),
    fun m => no_dual_biclique_three (MinorOf.has_dual m d)⟩

theorem HasDual.no_kuratowski (d : G.HasDual) : G.NoKuratowski := d.no_wagner.no_kuratowski

theorem Wagner.whitney (h : G.Wagner) : G.Whitney :=
  ⟨Planar.has_dual,fun d => h.mpr d.no_wagner⟩

theorem Kuratowski.whitney (h : G.Kuratowski) : G.Whitney := h.wagner.whitney

theorem whitney_apex (G : UGraph V E) : G.apex.Whitney := (wagner_apex G).whitney

end Xu.UGraph

namespace Xu.UGraph
variable {V E : Type*} {G : UGraph V E} [Fintype E]
theorem whitney_five [Fintype V] (n : G.order ≤ 5) : G.Whitney := (wagner_five n).whitney

theorem Wagner.maclane [Finite V] [DecidableEq V] [DecidableEq E] (h : G.Wagner) : G.MacLane :=
  (G.maclane_iff_whitney).mpr h.whitney

theorem Representation.dual_no_wagner [Fintype V] (R : G.PlaneGraph) :
    R.dual.NoWagner := by
  classical
  letI := R.faces_finite
  exact R.cycle_bond.symm.has_dual.no_wagner

end Xu.UGraph
