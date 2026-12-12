import XuGraph.Chapter03.VertexDisks
import XuGraph.Chapter03.FaceIdentities

namespace Xu.UGraph.Representation
open Set Metric unitInterval Topology
noncomputable section

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) {x y : V}

def touches (U : R.Face) (x : V) := R.point x ∈ closure U.points

theorem end_ne (s : ∀ e, ¬G.Loop e) (e : E) : R.first e ≠ R.last e := by
  have h := s e
  rwa [Loop,← R.endpoints e,Sym2.mk_isDiag_iff] at h

variable [Finite V] [Finite E]

theorem add_at (s : ∀ e, ¬G.Loop e) (n : x ≠ y) (U : R.Face)
    (a : R.touches U x) (b : R.touches U y) : (G.addEdge x y).Planar := by
  obtain ⟨D,d⟩ := R.vertex_disks
  obtain ⟨u,h,k⟩ := Metric.mem_closure_iff.mp a _ (D.pos x)
  obtain ⟨v,j,l⟩ := Metric.mem_closure_iff.mp b _ (D.pos y)
  have m : u ∈ closedBall (R.point x) (D.r x) := mem_closedBall.mpr ((dist_comm u _).trans_le k.le)
  have o : v ∈ closedBall (R.point y) (D.r y) := mem_closedBall.mpr ((dist_comm v _).trans_le l.le)
  have uv : u ≠ v := by rintro rfl; exact disjoint_left.mp (D.separate _ _ n) m o
  obtain ⟨p,i,hp⟩ := (ArcJoin.inside U.connected.isPreconnected (U.isOpen R.compact.isClosed)
    h j).take uv
  have dis : ∀ v, R.point v ∉ range p :=
    fun w t => U.outside (hp t) (R.vertex_mem w)
  obtain ⟨T,mx,my,le,t⟩ := D.shrink x y (isCompact_range p.continuous).isClosed dis
  let f (e : Option E) := e.elim x R.first
  let g (e : Option E) := e.elim y R.last
  let S (e : Option E) := e.elim (range p) (fun a => range (R.curve a))
  have ends : ∀ e, s(f e,g e) = (G.addEdge x y).ends e
    | none => rfl
    | some e => R.endpoints e
  have ne : ∀ e, f e ≠ g e
    | none => n
    | some e => R.end_ne s e
  have reach : ∀ e, T.reaches (S e) (f e) (g e) := by
    rintro (_|e)
    · change T.reaches (range p) x y
      exact ⟨u,by rwa [mx],v,by rwa [my],.inr ⟨p,i,Subset.rfl⟩⟩
    exact ⟨_,mem_closedBall_self (T.pos _).le,_,mem_closedBall_self (T.pos _).le,
      .inr ⟨R.curve e,R.curve_inj (R.end_ne s e),Subset.rfl⟩⟩
  have avoid : ∀ e, T.avoidsOther (S e) (f e) (g e)
    | none => t
    | some e => fun v hy hx => (d e v hy hx).mono_right (closedBall_subset_closedBall (le v))
  have sep : ∀ e k, ∀ z ∈ T.free, z ∈ S e ∩ S k → e = k := by
    rintro (_|e) (_|k) z q ⟨w,r⟩
    · rfl
    · obtain ⟨u,rfl⟩ := (show z ∈ range (R.curve k) from r)
      exact (U.outside (hp w) (R.edge_mem _ _)).elim
    · obtain ⟨u,rfl⟩ := (show z ∈ range (R.curve e) from w)
      exact (U.outside (hp r) (R.edge_mem _ _)).elim
    exact congrArg some (R.free_unique T q ⟨w,r⟩)
  obtain ⟨L,_⟩ := T.realize f g S ends ne reach avoid sep
  exact ⟨L⟩

theorem maximal_clique (s : G.MaximalPlanar) (U : R.Face) (a : R.touches U x)
    (b : R.touches U y) (n : x ≠ y) : G.Adj x y := by
  by_contra k
  exact s.2.2 x y n k (R.add_at s.1.1 n U a b)

end
end Xu.UGraph.Representation
