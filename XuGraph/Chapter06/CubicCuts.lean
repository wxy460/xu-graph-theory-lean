import XuGraph.Chapter06.TaitCubic
import XuGraph.Chapter04.StrongOrientation
import XuGraph.Chapter03.FlagPair
import XuGraph.Chapter04.SmallConnectivity

namespace Xu.UGraph
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

namespace Tait
open Finset
open scoped symmDiff

theorem flip_budget [DecidableEq E] (S T : Finset E) (small : T.card ≤ 3)
    (best : S.card ≤ (S ∆ T).card) : (S ∩ T).card ≤ 1 := by
  rw [symmDiff_eq_sup_sdiff_inf,sup_eq_union,inf_eq_inter,card_sdiff_of_subset
    (inter_subset_left.trans subset_union_left)] at best
  have a := card_union_add_card_inter S T
  have b := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  omega

theorem low_connectivity [Fintype V] [Fintype E] [DecidableEq V]
    (l : G.Loopless) (d : ∀ v, G.degree v ≤ 3) (a : G.KEdgeConnected k)
    (n : k ≤ G.order - 1) : G.KConnected k := by
  refine G.k_joined.mpr ⟨n,fun T t P st x i y j p => ?_⟩
  by_contra q
  haveI : Nontrivial V := ⟨x,y,fun e => q (e ▸ p)⟩
  let ok (S : Set V) := ∀ v ∉ T, v ∈ S ↔ P v
  let choices := Finset.univ.filter ok
  have c : {v | P v} ∈ choices := mem_filter.mpr ⟨mem_univ _,fun _ _ => Iff.rfl⟩
  obtain ⟨S,u,minimal⟩ := exists_min_image choices (fun S => (G.cutFin S).card) ⟨_,c⟩
  have s : ok S := (mem_filter.mp u).2
  have b := G.k_edge_iff.mp a S ⟨x,(s x i).mpr p⟩ ⟨y,mt (s y j).mp q⟩
  have one (v : V) (r : v ∈ T) : (G.cutFin S ∩ G.vertexCuts v).card ≤ 1 := by
    refine flip_budget _ _ ((size_cut l v).trans_le (d v)) ?_
    have o : S ∆ {v} ∈ choices := by
      refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
      have ne : z ≠ v := fun e => hz (e.symm ▸ r)
      simp [Set.mem_symmDiff,ne,s z hz]
    have e : G.cutFin S ∆ G.vertexCuts v = G.cutFin (S ∆ {v}) := by
      ext
      rw [mem_symmDiff,vertexCuts,G.mem_cutFin,G.mem_cutFin,G.mem_cutFin,
        G.cut_symmDiff,Set.mem_symmDiff]
    rw [e]
    exact minimal _ o
  have sub : G.cutFin S ⊆ T.biUnion fun v => G.cutFin S ∩ G.vertexCuts v := by
    intro e m
    obtain ⟨v,r,w,o,h⟩ := G.mem_cutFin.mp m
    have z : v ≠ w := fun d => o (d ▸ r)
    by_cases hv : v ∈ T
    · exact mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨m,(G.mem_vertexCuts h v).mpr
        (fun e => z (e.mp rfl).symm)⟩⟩
    have hw : w ∈ T := by
      by_contra hw
      exact o ((s w hw).mpr ((st v hv w hw ⟨e,h⟩).mp ((s v hv).mp r)))
    exact mem_biUnion.mpr ⟨w,hw,mem_inter.mpr ⟨m,(G.mem_vertexCuts h w).mpr
      (fun e => z (e.mpr rfl))⟩⟩
  have r := b.trans ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum one)))
  exact t.not_ge (by simpa using r)

theorem dual_three [Fintype V] [Fintype E] (R : G.PlaneGraph)
    (m : G.MaximalPlanar) (n : 4 ≤ G.order) [Fintype R.Face] :
    R.dual.ThreeConnected := by
  have big : 4 ≤ R.dual.order := by
    rw [R.dual_order]
    have a := R.euler (R.maximal_connected m)
    have b := m.edges (by omega)
    omega
  haveI : Nontrivial R.Face := Fintype.one_lt_card_iff_nontrivial.mp
    ((by decide : 1 < 4).trans_le big)
  obtain ⟨s,c,_⟩ := R.dual_triangulation m n
  apply R.dual.three_connected.mp
  apply low_connectivity s.1 (fun x => (c x).le) _ (by omega)
  apply R.dual.k_edge_iff.mpr
  intro S a b
  obtain ⟨e,t⟩ := R.dual.connected_iff_cut.mp R.dual_connected S a b
  exact R.dual_cut_lower m.1 S ⟨e,R.dual.mem_cutFin.mpr t⟩

end Tait

end

end Xu.UGraph
