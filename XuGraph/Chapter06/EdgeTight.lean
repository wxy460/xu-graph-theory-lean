import XuGraph.Chapter06.EdgeMinimal
import XuGraph.Chapter03.PlaneDegrees

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable [Fintype V] [Fintype E] [DecidableEq V]

noncomputable def near (G : UGraph V E) (x : V) := univ.filter (G.Adj x)

omit [Fintype E] [DecidableEq V] in
@[simp] theorem mem_near : y ∈ G.near x ↔ G.Adj x y :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Simple.near_card (s : G.Simple) (x : V) : (G.near x).card = G.degree x := by
  rw [← Set.ncard_coe_finset,← adjacent_count s]
  congr 1
  ext
  simp

noncomputable def topNear (G : UGraph V E) (k : ℕ) (x : V) :=
  (G.near x).filter fun y => G.degree y = k

noncomputable def lowNear (G : UGraph V E) (k : ℕ) (x : V) :=
  (G.near x).filter fun y => G.degree y ≠ k

@[simp] theorem mem_topNear : y ∈ G.topNear k x ↔ G.Adj x y ∧ G.degree y = k := by
  simp [topNear]

@[simp] theorem mem_lowNear : y ∈ G.lowNear k x ↔ G.Adj x y ∧ G.degree y ≠ k := by
  simp [lowNear]

theorem Simple.split_near (s : G.Simple) (k : ℕ) (x : V) :
    (G.topNear k x).card + (G.lowNear k x).card = G.degree x := by
  rw [← s.near_card x]
  exact card_filter_add_card_filter_not (fun y => G.degree y = k)

structure EdgeTight (G : UGraph V E) (k : ℕ) : Prop where
  simple : G.Simple
  max : G.maxDegree ≤ k
  index : G.chiEdge = k+1
  drops : ∀ e, (G.deletedEdge e).chiEdge = k

theorem ClassTwo.tight (s : G.ClassTwo) :
    ∃ S : Finset E, S.Nonempty ∧ (G.onEdges S).EdgeTight G.maxDegree := by
  haveI : Nonempty E := not_isEmpty_iff.mp fun p => by
    have q := s.2
    rw [G.edge_zero.mpr p] at q
    omega
  obtain ⟨S,n,t,u,r⟩ := G.minimal_edge_index
  refine ⟨S,n,simple_on s.1 S,u,t.trans s.2,fun e => ?_⟩
  exact Nat.succ.inj ((r e).trans s.2)

namespace EdgeTight

theorem bounded (h : G.EdgeTight k) (x : V) : G.degree x ≤ k :=
  (G.degree_top x).trans h.max

theorem attained (h : G.EdgeTight k) : G.maxDegree = k := by
  have t := (vizing h.simple).2
  rw [h.index] at t
  exact le_antisymm h.max (Nat.le_of_succ_le_succ t)

theorem obstacle (h : G.EdgeTight k) (t : G.ends e = s(x,y)) :
    ∃ c : E → Fin k, G.EdgeObstacle Set.univ e c x y := by
  have l : G.Loopless := h.simple.1
  have q : e ∈ G.incidentEdges x := mem_filter.mpr ⟨mem_univ _,by simp [Inc,t]⟩
  have p := card_pos.mpr ⟨e,q⟩
  rw [G.incident_card l] at p
  have pos := lt_of_lt_of_le p (h.bounded x)
  obtain ⟨b,u⟩ := chiEdge_le.mp (h.drops e).le
  let c : E → Fin k := fun f => if ne : f ≠ e then b ⟨f,ne⟩ else ⟨0,pos⟩
  refine ⟨c,l,trivial,t,?_,?_⟩
  · intro f mf g mg v i j w
    have a : f ≠ e := mf.2
    have d : g ≠ e := mg.2
    simp only [c,dif_pos a,dif_pos d] at w
    exact congrArg Subtype.val (u.incident v (x₁ := ⟨f,a⟩) (x₂ := ⟨g,d⟩) i j w)
  rintro ⟨a,d⟩
  have bad := chiEdge_le.mpr (show G.EdgeColorable k from ⟨a,edge_proper_univ.mp d⟩)
  rw [h.index] at bad
  omega

end EdgeTight

end Xu.UGraph
