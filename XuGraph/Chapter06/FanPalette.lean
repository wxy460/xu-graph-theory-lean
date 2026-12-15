import XuGraph.Chapter06.VizingAdjacency

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {u v w t : V} {g : E} {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}
  {d : E → Fin k} {p : G.Walk u w}

abbrev apartEdge (e : E) : Set E := univ \ {e}

structure FanPalette (G : UGraph V E) (e : E) (c : E → Fin k)
    (x y : V) (A B : Finset (Fin k)) (L : Set V) : Prop where
  obstacle : G.EdgeObstacle univ e c x y
  free : ∀ ⦃a⦄, a ∈ A → G.Missing (apartEdge e) c x a
  held : ∀ ⦃b⦄, b ∈ B → ∃ z ∈ L, G.FanReach univ e c x y z ∧ G.Missing (apartEdge e) c z b

namespace FanPalette

theorem start (o : G.EdgeObstacle univ e c x y) :
    G.FanPalette e c x y (G.omittedColors (apartEdge e) c x)
      (G.omittedColors (apartEdge e) c y) {y} :=
  ⟨o,fun _ a => mem_omittedColors.mp a,fun _ b => ⟨y,rfl,.refl,mem_omittedColors.mp b⟩⟩

theorem disjoint (s : G.FanPalette e c x y A B L) (h : i ∈ A) (m : i ∈ B) : False := by
  obtain ⟨_,_,q,r⟩ := s.held m
  exact s.obstacle.disjoint_center q (s.free h) r

theorem star (s : G.FanPalette e c x y A B L) (h : f ∈ apartEdge e)
    (r : G.ends f = s(x,v)) (q : c f ∈ B) : G.FanReach univ e c x y v := by
  obtain ⟨_,_,p,n⟩ := s.held q
  exact Relation.ReflTransGen.tail p ⟨f,h,r,n⟩

theorem extend (s : G.FanPalette e c x y A B L) (h : f ∈ apartEdge e)
    (r : G.ends f = s(x,v)) (q : c f ∈ B) :
    G.FanPalette e c x y A (B ∪ G.omittedColors (apartEdge e) c v) (insert v L) := by
  refine ⟨s.obstacle,s.free,fun n m => ?_⟩
  rcases Finset.mem_union.mp m with m|m
  · obtain ⟨z,t,p,j⟩ := s.held m
    exact ⟨z,mem_insert_of_mem _ t,p,j⟩
  exact ⟨v,mem_insert _ _,s.star h r q,mem_omittedColors.mp m⟩

theorem away (s : G.FanPalette e c x y A B L) (ha : a ∈ A)
    (whole : Whole G (twoEdgeColors (apartEdge e) c a b) p) (base : x ∈ p.vertices) :
    G.FanPalette e (outsideSwap c a b p.edgeSupport) x y A B L := by
  refine ⟨(s.obstacle.retain (s.free ha) .refl whole base).2,fun i r => ?_,fun j q => ?_⟩
  · simpa only [if_pos base] using BiTrail.omitted whole (s.free r)
  obtain ⟨z,l,h,r⟩ := s.held q
  refine ⟨z,l,(s.obstacle.retain (s.free ha) h whole base).1,?_⟩
  have d := BiTrail.omitted whole r
  by_cases y' : z ∈ p.vertices
  · rwa [if_pos y'] at d
  have t : j ≠ b := by
    rintro rfl
    exact y' (s.obstacle.inside (s.free ha) h r whole base)
  have m : j ≠ a := by rintro rfl; exact s.disjoint ha q
  rwa [if_neg y',Equiv.swap_apply_of_ne_of_ne m t] at d

variable [Finite E]

theorem other_end (s : G.FanPalette e c x y A B L) (ha : a ∈ A) (hb : b ∈ B)
    (whole : Whole G (twoEdgeColors (apartEdge e) c a b) p) (base : x ∈ p.vertices)
    (nt : t ≠ x) (out : t ∉ L)
    (q : G.Missing (apartEdge e) c t a ∨ G.Missing (apartEdge e) c t b) :
    t ∉ p.vertices := by
  intro mt
  obtain ⟨z,l,r,n⟩ := s.held hb
  have eq := BiTrail.endpoint s.obstacle.loops s.obstacle.proper whole
    (s.obstacle.inside (s.free ha) r n whole base) (.inr n)
  have dx := BiTrail.endpoint s.obstacle.loops s.obstacle.proper whole base (.inl (s.free ha))
  have dt := BiTrail.endpoint s.obstacle.loops s.obstacle.proper whole mt q
  have nz := s.obstacle.outside r
  grind

theorem swap (s : G.FanPalette e c x y A B L) (ha : a ∈ A) (hb : b ∈ B)
    (nt : t ≠ x) (out : t ∉ L)
    (q : G.Missing (apartEdge e) c t a ∨ G.Missing (apartEdge e) c t b) :
    ∃ d, G.FanPalette e d x y A B L ∧
      (∀ f ∈ apartEdge e, G.Inc f x → d f = c f) ∧
      (∀ g ∈ apartEdge e, G.Inc g t → d g = Equiv.swap a b (c g)) := by
  have ne : a ≠ b := by rintro rfl; exact s.disjoint ha hb
  obtain ⟨_,_,p,h,w⟩ := (s.obstacle.proper.thin ne).through s.obstacle.loops x
  refine ⟨_,s.away ha w h,fun _ m v => (BiTrail.outside w m v).trans (if_pos h),?_⟩
  exact fun _ m v => (BiTrail.outside w m v).trans (if_neg (s.other_end ha hb w h nt out q))

end FanPalette

end Xu.UGraph
