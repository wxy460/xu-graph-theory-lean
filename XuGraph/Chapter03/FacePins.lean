import XuGraph.Chapter03.ProtectedDisks

namespace Xu
open Set Metric unitInterval Topology
noncomputable section

theorem Region.ball_frontier {K : Set ℂ} (U : Region K) (k : IsClosed K)
    {p z : ℂ} {r : ℝ} (m : p ∈ K) (u : z ∈ U.points) (b : z ∈ ball p r) :
    ∃ a ∈ ball p r, a ∈ frontier U.points := by
  have v : 0 < r := dist_nonneg.trans_lt (mem_ball.mp b)
  have c := (convex_ball p r).isPreconnected
  by_contra! h
  apply U.outside (c.subset_of_closure_inter_subset (U.isOpen k)
    ⟨z,b,u⟩ _ (mem_ball_self v)) m
  rintro w ⟨i,a⟩
  exact interior_subset (by_contra fun g => h w a ⟨i,g⟩)

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} {R T : G.PlaneGraph} {D : Disks R.point}
  {x : V} {z : ℂ} {e : E}

theorem Adjusted.edge (k : R.Adjusted T D) (m : z ∈ range (T.curve e)) :
    z ∈ range (R.curve e) ∨ ∃ v, G.Inc e v ∧ z ∈ closedBall (R.point v) (D.r v) := by
  rw [R.halves]
  rcases k.2 e m with (h|h)|(h|h)
  · exact .inl (.inl h)
  · exact .inr ⟨R.first e,by rw [Inc,← R.endpoints];simp,h⟩
  · exact .inl (.inr h)
  exact .inr ⟨R.last e,by rw [Inc,← R.endpoints];simp,h⟩

def diskUnion (D : Disks R.point) := ⋃ v, closedBall (R.point v) (D.r v)

theorem Adjusted.others (k : R.Adjusted T D) (e : E) :
    T.others e ⊆ R.others e ∪ diskUnion (R := R) D := by
  rintro a (h|h)
  · rw [k.1] at h;exact .inl (.inl h)
  obtain ⟨i,w⟩ := mem_iUnion.mp h
  rcases k.edge w with m|⟨v,_,m⟩
  · exact .inl (.inr (mem_iUnion.mpr ⟨i,m⟩))
  exact .inr (mem_iUnion.mpr ⟨v,m⟩)

theorem Protected.only_isolate (h : R.Protected D) (k : R.Adjusted T D)
    (i : ∀ e, ¬G.Inc e x) (m : z ∈ T.carrier) (b : z ∈ ball (R.point x) (D.r x)) :
    z = T.point x := by
  have t (v : V) (n : z ∈ closedBall (R.point v) (D.r v)) : x = v :=
    by_contra fun a => disjoint_left.mp (D.separate x v a) (ball_subset_closedBall b) n
  rw [k.1]
  rcases m with p|p
  · rw [k.1] at p
    obtain ⟨v,q⟩ := p
    exact q.symm.trans (congrArg R.point (t v (q ▸ mem_closedBall_self (D.pos _).le)).symm)
  obtain ⟨d,w⟩ := mem_iUnion.mp p
  rcases k.edge w with l|⟨v,j,l⟩
  · have ne := i d
    rw [Inc,← R.endpoints,Sym2.mem_iff,not_or] at ne
    exact (disjoint_left.mp (h.other d _ ne.1 ne.2) l (ball_subset_closedBall b)).elim
  exact (i d ((t v l).symm ▸ j)).elim

variable [Finite V] [Finite E] {U : R.Face}

theorem Protected.edge_pin (h : R.Protected D) (ne : R.first e ≠ R.last e)
    (i : e ∈ R.boundary U) (a : G.Inc e x) :
    ∃ z ∈ U.points, ∀ T : G.PlaneGraph, R.Adjusted T D →
      ∀ W : T.Face, z ∈ W.points → T.touches W x := by
  let p := R.curve e Pieces.mid
  let K := R.others e ∪ diskUnion (R := R) D
  have c : IsClosed K := (R.others_compact e).isClosed.union
    (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have m : p ∉ K := by
    rintro (b|b)
    · exact R.not_others e Pieces.mid_inside b
    obtain ⟨v,t⟩ := mem_iUnion.mp b
    exact h.mid_out ne v t
  obtain ⟨r,j,d⟩ := Disks.avoid_set p K c m
  obtain ⟨z,u,b⟩ := Metric.mem_closure_iff.mp (R.open_arc_closure i Pieces.mid_inside) _ j
  refine ⟨z,u,fun T k W l => ?_⟩
  have mem : p ∈ T.carrier := .inr (mem_iUnion.mpr ⟨e,h.mid_preserved k ne⟩)
  obtain ⟨w,f,g⟩ := W.ball_frontier T.compact.isClosed mem l
    (mem_ball.mpr ((dist_comm _ _).trans_lt b))
  have o : w ∉ T.others e := fun t => disjoint_left.mp d (k.others e t) (ball_subset_closedBall f)
  obtain ⟨s,q,rfl⟩ := (T.arc_or_others e (W.border T.compact.isClosed g)).resolve_right o
  exact T.touches_of_inc ⟨s,q,g⟩ a

theorem Protected.vertex_pin (h : R.Protected D) (l : ∀ i, ¬G.Loop i) (a : R.touches U x) :
    ∃ z ∈ U.points, ∀ T : G.PlaneGraph, R.Adjusted T D →
      ∀ W : T.Face, z ∈ W.points → T.touches W x := by
  by_cases q : ∃ e, G.Inc e x
  · obtain ⟨e,u⟩ := q
    have n := R.end_ne l e
    have adj : G.Adj (R.first e) (R.last e) := ⟨e,(R.endpoints e).symm⟩
    have b : ∃ y, x ≠ y ∧ G.Adj x y := by
      rw [Inc,← R.endpoints,Sym2.mem_iff] at u
      rcases u with rfl|rfl
      · exact ⟨_,n,adj⟩
      exact ⟨_,n.symm,G.adj_symm adj⟩
    obtain ⟨y,j,v⟩ := b
    obtain ⟨d,t,m⟩ := R.edge_at_touch a j v
    exact h.edge_pin (R.end_ne l d) t m
  obtain ⟨z,u,b⟩ := Metric.mem_closure_iff.mp a _ (D.pos x)
  refine ⟨z,u,fun T k W j => ?_⟩
  have mem : R.point x ∈ T.carrier := by rw [← k.1];exact T.vertex_mem x
  obtain ⟨w,f,g⟩ := W.ball_frontier T.compact.isClosed mem j
    (mem_ball.mpr ((dist_comm _ _).trans_lt b))
  have eq := h.only_isolate k (not_exists.mp q) (W.border T.compact.isClosed g) f
  change T.point x ∈ closure W.points
  exact eq ▸ g.1

end UGraph.Representation
end
end Xu
