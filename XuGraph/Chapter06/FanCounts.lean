import XuGraph.Chapter06.FanDisjoint

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

noncomputable def omittedColors (G : UGraph V E) (S : Set E) (c : E → Fin k) (x : V) :=
  univ.filter (G.Missing S c x)

@[simp] theorem mem_omittedColors : i ∈ G.omittedColors S c x ↔ G.Missing S c x i :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable [Fintype E] [DecidableEq V]

def bundle (G : UGraph V E) (x y : V) := univ.filter fun e => G.ends e = s(x,y)

theorem Simple.bundle_le (s : G.Simple) (x y : V) : (G.bundle x y).card ≤ 1 := by
  apply card_le_one.mpr
  exact fun _ a _ b => s.2 ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)

theorem missing_count (G : UGraph V E) (S : Set E) (c : E → Fin k) (x : V) :
    (G.omittedColors S c x).card + (((G.incidentEdges x).filter fun e => e ∈ S).image c).card = k := by
  let A := ((G.incidentEdges x).filter fun e => e ∈ S).image c
  have h : G.omittedColors S c x = univ \ A := by
    ext i
    simp [A,incidentEdges,Missing]
    grind
  rw [h,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]

theorem missing_degree (l : G.Loopless) (S : Set E) (c : E → Fin k) (x : V) :
    k ≤ (G.omittedColors S c x).card + G.degree x := by
  have a := G.missing_count S c x
  have b := (card_image_le (f := c)).trans (card_filter_le (G.incidentEdges x) (fun e => e ∈ S))
  rw [G.incident_card l] at b
  omega

theorem missing_lt (l : G.Loopless) (S : Set E) (c : E → Fin k) (p : G.Inc e x) (o : e ∉ S) :
    k < (G.omittedColors S c x).card + G.degree x := by
  have t : ((G.incidentEdges x).filter (fun f => f ∈ S)) ⊂ G.incidentEdges x :=
    ⟨filter_subset _ _,fun j => o (mem_filter.mp (j (mem_filter.mpr ⟨mem_univ _,p⟩))).2⟩
  have b := lt_of_le_of_lt (card_image_le (f := c)) (card_lt_card t)
  rw [G.incident_card l] at b
  have a := G.missing_count S c x
  omega

theorem missing_strict (l : G.Loopless) (S : Set E) (c : E → Fin k) (p : G.Inc e x) :
    k < (G.omittedColors (S \ {e}) c x).card + G.degree x :=
  missing_lt l _ c p (fun h => h.2 rfl)

variable [Fintype V]

def maxMultiplicity (G : UGraph V E) : ℕ :=
  univ.sup fun p : V × V => (G.bundle p.1 p.2).card

theorem bundle_le_max (G : UGraph V E) (x y : V) : (G.bundle x y).card ≤ G.maxMultiplicity :=
  le_sup (f := fun p : V × V => (G.bundle p.1 p.2).card) (mem_univ (x,y))

theorem EdgeObstacle.enough (o : G.EdgeObstacle S e c x y) (t : G.maxDegree ≤ k)
    (p : G.Inc e v) : ∃ i, G.Missing (S \ {e}) c v i := by
  have u := missing_strict o.loops S c p
  have a := (G.degree_top v).trans t
  obtain ⟨i,b⟩ := card_pos.mp (show 0 < (G.omittedColors (S \ {e}) c v).card by omega)
  exact ⟨i,mem_omittedColors.mp b⟩

theorem EdgeObstacle.vizing (o : G.EdgeObstacle S e c x y)
    (b : ∀ v, (G.bundle x v).card ≤ m) (t : G.maxDegree + m ≤ k) : False := by
  obtain ⟨i,b₀⟩ := o.enough (by omega) (v := x) (by simp [Inc,o.ends])
  let U := univ.filter (G.FanReach S e c x y)
  let P := G.omittedColors (S \ {e}) c
  have enter (v : V) : v ∈ U ↔ G.FanReach S e c x y v :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have lower : ∑ _ ∈ U, m < ∑ v ∈ U, (P v).card := by
    refine sum_lt_sum ?_ ⟨y,(enter y).mpr .refl,?_⟩
    · intro v _
      have a := missing_degree o.loops (S \ {e}) c v
      have d := G.degree_top v
      unfold P
      omega
    have a := missing_strict o.loops S c (x := y) (e := e) (by simp [Inc,o.ends])
    have d := G.degree_top y
    unfold P
    omega
  have dis : (↑U : Set V).PairwiseDisjoint P := by
    intro a ha b hb d
    exact disjoint_left.mpr fun _ f g =>
      d (o.disjoint_leaves b₀ ((enter a).mp ha) ((enter b).mp hb)
        (mem_omittedColors.mp f) (mem_omittedColors.mp g))
  have sub : U.biUnion P ⊆ (U.biUnion (G.bundle x)).image c := by
    intro j r
    obtain ⟨v,a,q⟩ := mem_biUnion.mp r
    obtain ⟨f,_,w,h,k,l,_⟩ := o.expand ((enter _).mp a) (mem_omittedColors.mp q)
    exact mem_image.mpr ⟨f,mem_biUnion.mpr ⟨w,(enter _).mpr k,mem_filter.mpr ⟨mem_univ _,h⟩⟩,l⟩
  rw [← card_biUnion dis] at lower
  exact (not_lt_of_ge ((card_le_card sub).trans (card_image_le.trans
    (card_biUnion_le.trans (sum_le_sum fun v _ => b v))))) lower

end Xu.UGraph
