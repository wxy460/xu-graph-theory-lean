import XuGraph.Chapter03.AccessibleDrawing

namespace Xu.UGraph.Representation
open Set
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F}
   {R : G.PlaneGraph} {T : H.PlaneGraph} {x y : V}

def share (R : G.PlaneGraph) (x y : V) :=
  ∃ U : R.Face, R.touches U x ∧ R.touches U y

theorem share.symm (h : R.share x y) : R.share y x :=
  let ⟨U,a,b⟩ := h
  ⟨U,b,a⟩

variable [Finite V] [Finite E]

theorem child_closure (R : G.PlaneGraph) {K : Set ℂ} (k : IsClosed K)
    (s : K ⊆ R.carrier) (U : Region K) {z : ℂ} (h : z ∈ closure U.points) :
    ∃ W : R.Face, W.points ⊆ U.points ∧ z ∈ closure W.points := by
  letI := R.faces_finite
  let B := {W : R.Face // W.points ⊆ U.points}
  have c : U.points ⊆ closure (⋃ W : B, W.val.points) := by
    intro q m
    apply _root_.mem_closure_iff.mpr
    intro A o a
    obtain ⟨p,b,l,t⟩ := R.complement_dense.exists_mem_open
      (o.inter (U.isOpen k)) ⟨q,a,m⟩
    let W : R.Face := Region.atPoint b
    have g : W.points ⊆ U.points := U.maximal W.connected.isPreconnected
      (W.outside.trans (compl_subset_compl.mpr s)) (Region.contains b) t
    exact ⟨p,l,mem_iUnion.mpr ⟨⟨W,g⟩,Region.contains b⟩⟩
  have m := closure_minimal c isClosed_closure h
  rw [closure_iUnion_of_finite] at m
  obtain ⟨W,b⟩ := mem_iUnion.mp m
  exact ⟨W.val,W.property,b⟩

theorem touches_subface (R : G.PlaneGraph) {K : Set ℂ} {U : Region K}
    {W : R.Face} (s : W.points ⊆ U.points) (t : R.point x ∈ closure U.points)
    (c : ∀ z ∈ R.carrier, z ∉ K → z = R.point x ∨ ∃ e, G.Inc e x ∧ z ∈ R.openArc e) :
    R.touches W x := by
  by_contra n
  have q : closure W.points ∩ U.points ⊆ W.points := by
    rintro z ⟨a,b⟩
    by_cases m : z ∈ R.carrier
    · rcases c z m (U.outside b) with rfl|⟨e,i,p,j,rfl⟩
      · exact (n a).elim
      exact (n (R.touches_of_inc ⟨p,j,a,fun u => W.outside (interior_subset u) m⟩ i)).elim
    exact W.closure_out R.compact.isClosed a m
  have a := U.connected.isPreconnected.subset_of_closure_inter_subset
    (W.isOpen R.compact.isClosed) ⟨_,s W.anchor_mem,W.anchor_mem⟩ q
  exact n (closure_mono a t)

theorem share_subface (R : G.PlaneGraph) {K : Set ℂ} (k : IsClosed K)
    (b : K ⊆ R.carrier) {U : Region K} (u : R.point x ∈ closure U.points)
    (v : R.point y ∈ closure U.points)
    (c : ∀ z ∈ R.carrier, z ∉ K → z = R.point x ∨ ∃ e, G.Inc e x ∧ z ∈ R.openArc e) :
    R.share x y := by
  obtain ⟨W,s,m⟩ := R.child_closure k b U v
  exact ⟨W,R.touches_subface s u c,m⟩

theorem share_of_adj (R : G.PlaneGraph) (h : G.Adj x y) : R.share x y := by
  obtain ⟨e,k⟩ := h
  obtain ⟨U,m⟩ := R.incident_exists e
  exact ⟨U,R.touches_of_inc m (by rw [Inc,k];simp),R.touches_of_inc m (by rw [Inc,k];simp)⟩

theorem Accessible.spoke (a : R.Accessible) (n : x ≠ y) (h : R.share x y) :
    ∃ T : (G.addEdge x y).PlaneGraph, T.Accessible ∧ T.point = R.point ∧
      R.carrier ⊆ T.carrier ∧ ∀ z, R.share x z → T.share x z := by
  obtain ⟨U,b,d⟩ := h
  obtain ⟨T,k,m,s,u⟩ := a.insert n U b d
  refine ⟨T,k,m,s,?_⟩
  rintro z ⟨W,i,j⟩
  apply T.share_subface R.compact.isClosed s (U := W)
  · rw [m];exact i
  · rw [m];exact j
  exact fun _ g r => .inr ⟨none,Sym2.mem_mk_left _ _,(u g).resolve_left r⟩

end Xu.UGraph.Representation
