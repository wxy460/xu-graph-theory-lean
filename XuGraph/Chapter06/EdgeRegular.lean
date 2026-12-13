import XuGraph.Chapter06.EdgeIndex
import XuGraph.Chapter05.Factors
import XuGraph.Chapter05.MatchedPoints
import XuGraph.Chapter01.GirthBounds

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

theorem Resolution.edge {I : Type*} {f : E → I} (t : G.Resolution f) (j : I ↪ Fin k) :
    G.EdgeColoring k (j ∘ f) := by
  apply edge_iff_classes.mpr
  intro i e a g b x h q
  have w : f e = f g := j.injective ((show j (f e) = i from a).trans (Eq.symm b))
  exact (t (f g)).1.free w rfl h q

theorem EdgeColoring.packed [Fintype E] (h : G.EdgeColoring k c) (l : G.Loopless) :
    G.size ≤ k * G.matchNumber := by
  have t : G.MatchingPartition (colorClass c) := (edge_iff_classes.mp h).partition
  rw [← t.total]
  calc
    _ ≤ ∑ _i : Fin k, G.matchNumber := by
      apply Finset.sum_le_sum
      intro i _
      rcases (edge_iff_matching l).mp h i with z|m
      · simp [z]
      obtain ⟨u,_⟩ := m.2.1
      letI : Nonempty E := ⟨u⟩
      obtain ⟨_,a⟩ := maximum_exists l
      rw [a.number]
      exact a.2 _ m
    _ = _ := by simp

theorem EdgeColoring.volume [Fintype V] [Fintype E] (h : G.EdgeColoring k c) (l : G.Loopless) :
    G.size ≤ k * (G.order / 2) := by
  have t : G.MatchingPartition (colorClass c) := (edge_iff_classes.mp h).partition
  rw [← t.total]
  calc
    _ ≤ ∑ _i : Fin k, G.order / 2 := by
      apply Finset.sum_le_sum
      intro i _
      rcases (edge_iff_matching l).mp h i with z|m
      · simp [z]
      have r := m.bound
      rw [Nat.card_eq_fintype_card] at r
      unfold order
      omega
    _ = _ := by simp

variable [Fintype E] [DecidableEq V]

theorem EdgeColoring.full (h : G.EdgeColoring k c) (l : G.Loopless) (a : G.degree x = k) (i : Fin k) :
    ∃! e, c e = i ∧ G.Inc e x := by
  have w : (G.incidentEdges x).image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    refine Eq.trans ?_ ((G.incident_card l x).trans a)
    exact Finset.card_image_of_injOn (fun _ m _ n => h.incident x (Finset.mem_filter.mp m).2
      (Finset.mem_filter.mp n).2)
  obtain ⟨e,u,s⟩ := Finset.mem_image.mp (w.symm ▸ Finset.mem_univ i : i ∈ (G.incidentEdges x).image c)
  have r : G.Inc e x := (Finset.mem_filter.mp u).2
  exact ⟨e,⟨s,r⟩,fun _ p => h.incident x p.2 r (p.1.trans s.symm)⟩

theorem EdgeColoring.resolution (h : G.EdgeColoring k c) (l : G.Loopless) (a : G.Regular k) :
    G.Resolution c := (resolution_at l).mpr fun i x => h.full l (a x) i

theorem Regular.one_factor_iff (r : G.Regular k) (l : G.Loopless) (p : 0 < k) :
    G.Factorable 1 ↔ G.EdgeColorable k := by
  constructor
  · rintro ⟨n,_,f,t⟩
    have a := regular_of_partition t
    obtain ⟨v⟩ := G.vertices
    have u := (a v).symm.trans (r v)
    rw [mul_one] at u
    subst n
    have h : G.Resolution f := by
      intro i
      simpa using (one_factor l).mp (t i)
    exact ⟨_,h.edge (Function.Embedding.refl _)⟩
  rintro ⟨_,h⟩
  letI : NeZero k := ⟨p.ne'⟩
  exact (EdgeColoring.resolution h l r).factorable

variable [Fintype V]

theorem Regular.odd_edges (r : G.Regular k) (l : G.Loopless) (p : 0 < k) (o : Odd G.order) :
    k < G.chiEdge := by
  by_contra! le
  obtain ⟨_,h⟩ := chiEdge_le.mp le
  have m := EdgeColoring.volume h l
  have j := G.regular_count r
  obtain ⟨n,t⟩ := o
  rw [t,show (2*n+1)/2 = n by omega] at m
  rw [t] at j
  nlinarith

theorem Regular.class_one_iff (r : G.Regular k) (s : G.Simple) (p : 0 < k) :
    G.ClassOne ↔ G.Factorable 1 := by
  rw [r.one_factor_iff s.1 p,← chiEdge_le,ClassOne,G.regular_max r]
  have t := Loopless.edge_lower (G := G) s.1
  rw [G.regular_max r] at t
  exact ⟨fun h => h.2.le,fun h => ⟨s,le_antisymm h t⟩⟩

end Xu.UGraph
