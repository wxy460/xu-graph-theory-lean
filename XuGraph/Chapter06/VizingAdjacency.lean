import XuGraph.Chapter06.EdgeTight

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable [Fintype V] [Fintype E] [DecidableEq V]

theorem EdgeObstacle.top_leaves {S : Set E} (o : G.EdgeObstacle S e c x y)
    (s : G.Simple) (t : G.maxDegree ≤ k) :
    k+1 ≤ G.degree y + ((G.topNear k x).erase y).card := by
  obtain ⟨i,b₀⟩ := o.enough t (v := x) (by simp [Inc,o.ends])
  let U := univ.filter (G.FanReach S e c x y)
  let P := G.omittedColors (S \ {e}) c
  have reach (v : V) : v ∈ U ↔ G.FanReach S e c x y v :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have dis : (↑U : Set V).PairwiseDisjoint P := by
    intro a ha b hb d
    exact disjoint_left.mpr fun _ f g =>
      d (o.disjoint_leaves b₀ ((reach a).mp ha) ((reach b).mp hb)
        (mem_omittedColors.mp f) (mem_omittedColors.mp g))
  have sub : U.biUnion P ⊆ ((U.erase y).biUnion (G.bundle x)).image c := by
    intro j r
    obtain ⟨v,a,q⟩ := mem_biUnion.mp r
    obtain ⟨f,m,w,h,b,p,_⟩ := o.expand ((reach _).mp a) (mem_omittedColors.mp q)
    have n : w ≠ y := by
      rintro rfl
      exact m.2 (s.2 (h.trans o.ends.symm))
    exact mem_image.mpr ⟨f,mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨n,(reach _).mpr b⟩,
      mem_filter.mpr ⟨mem_univ _,h⟩⟩,p⟩
  have cap : ∑ v ∈ U, (P v).card ≤ (U.erase y).card := by
    rw [← card_biUnion dis]
    apply (card_le_card sub).trans
    apply card_image_le.trans
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s := U.erase y) (fun v _ => s.bundle_le x v))
  have base := missing_strict o.loops S c (x := y) (e := e) (by simp [Inc,o.ends])
  have miss : ((U.erase y).filter fun z => ¬ G.degree z = k).card ≤
      ∑ v ∈ U.erase y, (P v).card := by
    rw [card_filter]
    apply sum_le_sum
    intro v _
    have bound := (G.degree_top v).trans t
    have q := missing_degree o.loops (S \ {e}) c v
    unfold P
    split <;> omega
  have up : ((U.erase y).filter fun z => G.degree z = k) ⊆ (G.topNear k x).erase y := by
    intro v a
    obtain ⟨l,d⟩ := mem_filter.mp a
    obtain ⟨n,u⟩ := mem_erase.mp l
    obtain ⟨f,_,b⟩ := ((reach _).mp u).incident o.edge o.ends
    exact mem_erase.mpr ⟨n,mem_topNear.mpr ⟨⟨f,b⟩,d⟩⟩
  have z := card_filter_add_card_filter_not (s := U.erase y) (fun z => G.degree z = k)
  have b := card_le_card up
  rw [← add_sum_erase _ _ ((reach y).mpr .refl)] at cap
  unfold P at miss cap
  omega

namespace EdgeTight

theorem adjacency (h : G.EdgeTight k) (a : G.Adj x y) :
    k+1 ≤ G.degree y + ((G.topNear k x).erase y).card := by
  obtain ⟨_,t⟩ := a
  obtain ⟨_,o⟩ := h.obstacle t
  exact o.top_leaves h.simple h.max

theorem sum_degrees (h : G.EdgeTight k) (a : G.Adj x y) :
    k+2 ≤ G.degree x + G.degree y := by
  have j : (G.topNear k x).erase y ⊆ (G.near x).erase y :=
    erase_subset_erase _ (filter_subset _ _)
  have b := card_le_card j
  rw [card_erase_of_mem (mem_near.mpr a),h.simple.near_card] at b
  have m := h.adjacency a
  have p := h.bounded y
  omega

theorem top_count (h : G.EdgeTight k) (a : G.Adj x y) :
    2 ≤ (G.topNear k x).card := by
  have t := h.adjacency a
  by_cases d : G.degree y = k
  · rw [card_erase_of_mem (mem_topNear.mpr ⟨a,d⟩)] at t
    omega
  have l := h.bounded y
  have m := card_le_card (erase_subset y (G.topNear k x))
  omega

theorem low_count (h : G.EdgeTight k) (a : G.Adj x y) :
    (G.lowNear k x).card + (k-G.degree x) < G.degree y := by
  have t := h.adjacency a
  have m := card_le_card (erase_subset y (G.topNear k x))
  have p := h.simple.split_near k x
  have q := h.bounded x
  omega

end EdgeTight

end Xu.UGraph
