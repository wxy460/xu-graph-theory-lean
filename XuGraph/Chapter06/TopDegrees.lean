import XuGraph.Chapter06.VizingAdjacency
import XuGraph.Chapter06.DegreeRarity

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
theorem edges_degree_le (G : UGraph V E) (S : Finset E) (x : V) :
    (G.onEdges S).degree x ≤ G.degree x := by
  have m : G.degreeOn S x = (G.onEdges S).degree x :=
    sum_subtype _ (p := fun i => i ∈ S) (fun _ => Iff.rfl) (fun e => multiplicity x (G.ends e))
  rw [← m]
  exact sum_le_sum_of_subset (subset_univ _)

theorem ClassTwo.triplet (h : G.ClassTwo) :
    ∃ x, G.degree x = G.maxDegree ∧ 2 ≤ (G.topNear G.maxDegree x).card := by
  obtain ⟨S,⟨e,m⟩,t⟩ := h.tight
  let K := G.onEdges S
  have promote (x : V) (v : K.degree x = G.maxDegree) : G.degree x = G.maxDegree :=
    le_antisymm (G.degree_top x) (v.ge.trans (G.edges_degree_le S x))
  obtain ⟨⟨u,v⟩,r⟩ := Sym2.mk_surjective (G.ends e)
  have a : K.Adj u v := ⟨⟨e,m⟩,r.symm⟩
  have w := t.top_count a
  obtain ⟨x,b⟩ := card_pos.mp (show 0 < (K.topNear G.maxDegree u).card from (show 0 < 2 by decide).trans_le w)
  obtain ⟨d,c⟩ := mem_topNear.mp b
  refine ⟨x,promote x c,(t.top_count (K.adj_symm d)).trans (card_le_card ?_)⟩
  intro y j
  obtain ⟨⟨f,p⟩,l⟩ := mem_topNear.mp j
  exact mem_topNear.mpr ⟨⟨f.val,p⟩,promote y l⟩

theorem ClassTwo.tied (h : G.ClassTwo) :
    ∃ x, G.degree x = G.maxDegree ∧ ∃ y ≠ x, G.degree y = G.maxDegree := by
  obtain ⟨x,m,p⟩ := h.triplet
  obtain ⟨y,i⟩ := card_pos.mp (show 0 < (G.topNear G.maxDegree x).card by omega)
  obtain ⟨a,t⟩ := mem_topNear.mp i
  have f : (G.toSimpleGraph h.1).Adj x y := a
  exact ⟨x,m,y,f.ne.symm,t⟩

theorem Simple.unique_first (s : G.Simple) (p : ∀ x y,
    G.degree x = G.maxDegree → G.degree y = G.maxDegree → x = y) : G.ClassOne := by
  rcases s.classify with u|u
  · exact u
  obtain ⟨x,h,y,n,d⟩ := u.tied
  exact (n (p y x d h)).elim

namespace DegreeRace
variable [DecidableEq E]

omit [Fintype V] in
theorem thin (s : G.Simple) : Thin G.incidentEdges := by
  intro x y n
  apply card_le_one.mpr
  intro e i f j
  obtain ⟨a,b⟩ := mem_inter.mp i
  obtain ⟨c,d⟩ := mem_inter.mp j
  exact G.incident_unique s n (mem_filter.mp a).2 (mem_filter.mp b).2
    (mem_filter.mp c).2 (mem_filter.mp d).2

omit [Fintype V] in
theorem level_eq (s : G.Simple) (S : Finset E) (x : V) :
    level (G.incidentEdges x) S = (G.onEdges S).degree x := by
  rw [← (G.onEdges S).incident_card (simple_on s S).1 x]
  unfold level
  symm
  refine card_bij (fun e _ => e.val) (fun e h =>
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,e.property⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro e h
  obtain ⟨a,b⟩ := mem_inter.mp h
  exact ⟨⟨e,b⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩,rfl⟩

theorem not_first {S : Finset E} (s : G.Simple) (p : ¬(G.onEdges S).ClassOne) :
    S ∈ bad G.incidentEdges := by
  obtain ⟨x,h,y,n,d⟩ := ((simple_on s S).classify.resolve_left p).tied
  refine mem_filter.mpr ⟨mem_univ _,x,fun z => ?_,y,n,?_⟩
  · rw [level_eq s,level_eq s,h]
    exact (G.onEdges S).degree_top z
  rw [level_eq s,level_eq s,h,d]

end DegreeRace

end Xu.UGraph
