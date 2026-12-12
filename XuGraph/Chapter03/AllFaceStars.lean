import XuGraph.Chapter03.FaceSpokes

namespace Xu.UGraph.Representation
open Set
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} (R : G.PlaneGraph)

def centers : UGraph (V ⊕ R.Face) E :=
  ⟨G.vertices.map Sum.inl,fun e => (G.ends e).map Sum.inl⟩

def pins : V ⊕ R.Face ↪ ℂ where
  toFun := Sum.elim R.point Region.anchor
  inj' := by
    rintro (x|U) (y|W) h
    · exact congrArg Sum.inl (R.point.injective h)
    · exact (W.anchor_out ((show R.point x = W.anchor from h) ▸ R.vertex_mem x)).elim
    · exact (U.anchor_out ((show U.anchor = R.point y from h).symm ▸ R.vertex_mem y)).elim
    exact congrArg Sum.inr (U.eq_of_mem W ((show U.anchor = W.anchor from h) ▸ U.anchor_mem)
      W.anchor_mem)

def pinned : R.centers.PlaneGraph where
  point := R.pins
  first e := .inl (R.first e)
  last e := .inl (R.last e)
  endpoints e := congrArg (Sym2.map Sum.inl) (R.endpoints e)
  curve e := R.curve e
  avoids e t i := by
    rintro (x|U) h
    · exact R.avoids _ _ i x h
    exact U.anchor_out ((show R.curve e t = U.anchor from h) ▸ R.edge_mem _ _)
  unique := R.unique

theorem pinned_set : R.pinned.carrier = R.carrier ∪ range (Region.anchor (K := R.carrier)) := by
  apply Subset.antisymm
  · rintro z (⟨x|U,rfl⟩|h)
    · exact .inl (R.vertex_mem _)
    · exact .inr ⟨U,rfl⟩
    exact .inl (.inr h)
  rintro z ((⟨x,rfl⟩|h)|⟨U,rfl⟩)
  · exact R.pinned.vertex_mem (.inl x)
  · exact .inr h
  exact R.pinned.vertex_mem (.inr U)

variable [Finite V] [Finite E]

theorem pins_accessible (a : R.Accessible) : R.pinned.Accessible := by
  letI := R.faces_finite
  intro x
  rw [R.pinned_set]
  apply RadialAccess.union _ (RadialAccess.finite (finite_range _))
  cases x with
  | inl v => exact a v
  | inr U => exact RadialAccess.of_closed R.compact.isClosed U.anchor_out

theorem pins_share (U : R.Face) {x : V} (m : R.touches U x) :
    R.pinned.share (.inr U) (.inl x) := by
  letI := R.faces_finite
  let A := range (fun i : {W : R.Face // W ≠ U} => i.val.anchor)
  let K := R.carrier ∪ A
  have n : U.points ⊆ Kᶜ := by
    rintro z b (t|⟨i,rfl⟩)
    · exact U.outside b t
    exact i.property (i.val.eq_of_mem U i.val.anchor_mem b)
  obtain ⟨W,w⟩ := U.fresh (show R.carrier ⊆ K from subset_union_left) n
  have c : IsClosed K := R.compact.isClosed.union (finite_range _).isClosed
  have s : K ⊆ R.pinned.carrier := by
    rw [R.pinned_set]
    exact union_subset_union_right _ (fun _ ⟨i,h⟩ => ⟨i.val,h⟩)
  apply R.pinned.share_subface c s (U := W)
  · rw [w];exact subset_closure U.anchor_mem
  · rw [w];exact m
  intro z u b
  rw [R.pinned_set] at u
  obtain ⟨i,rfl⟩ := u.resolve_left (fun j => b (.inl j))
  have eq : i = U := by_contra fun k => b (.inr ⟨⟨i,k⟩,rfl⟩)
  exact .inl (congrArg Region.anchor eq)

theorem draw_stars (S : Finset (R.Face × V)) :
    ∀ {F : Type v} {H : UGraph (V ⊕ R.Face) F} [Finite F] (T : H.PlaneGraph),
      T.Accessible → T.point = R.pins → R.carrier ⊆ T.carrier →
      (∀ U x, R.touches U x → T.share (.inr U) (.inl x)) →
      ∃ (D : Type v) (L : UGraph (V ⊕ R.Face) D), Finite D ∧ L.Planar ∧
        (∀ y z, H.Adj y z → L.Adj y z) ∧
        ∀ U x, (U,x) ∈ S → R.touches U x → L.Adj (.inr U) (.inl x) := by
  classical
  letI := R.faces_finite
  induction S using Finset.induction_on with
  | empty =>
    exact fun T _ _ _ _ => ⟨_,_,inferInstance,⟨T⟩,fun _ _ h => h,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨U,x⟩ := i
    intro F H f T a p s h
    by_cases j : R.touches U x
    · have m : T.point (.inr U) ∈ U.points := by rw [p];exact U.anchor_mem
      obtain ⟨B,b,w,l,_,u,z⟩ := add_spoke a Sum.inr_ne_inl (h _ _ j) R.compact.isClosed s m
      have r (W : R.Face) (y : V) (d : R.touches W y) : B.share (.inr W) (.inl y) := by
        by_cases n : W = U
        · subst W;exact u _ (h _ _ d)
        exact z _ _ ⟨W,n,by rw [p];exact W.anchor_mem⟩ (h _ _ d)
      obtain ⟨D,L,g,q,t,k⟩ := ih B b (w.trans p) (s.trans l) r
      refine ⟨D,L,g,q,fun _ _ a => t _ _ (keeps_adj a),?_⟩
      intro W y i o
      rcases Finset.mem_insert.mp i with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact t _ _ ⟨none,rfl⟩
      exact k _ _ e o
    obtain ⟨D,L,g,q,t,k⟩ := ih T a p s h
    refine ⟨D,L,g,q,t,fun W y i o => k _ _ ?_ o⟩
    apply (Finset.mem_insert.mp i).resolve_left
    intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact j o

theorem all_stars (a : R.Accessible) :
    ∃ (D : Type v) (L : UGraph (V ⊕ R.Face) D), Finite D ∧ L.Planar ∧
      (∀ x y, G.Adj x y → L.Adj (.inl x) (.inl y)) ∧
      ∀ U x, R.touches U x → L.Adj (.inr U) (.inl x) := by
  classical
  letI := R.faces_finite
  letI := Fintype.ofFinite (R.Face × V)
  obtain ⟨D,L,k,p,b,h⟩ := R.draw_stars Finset.univ R.pinned (R.pins_accessible a)
    rfl (by rw [R.pinned_set];exact subset_union_left) (fun U _ => R.pins_share U)
  refine ⟨D,L,k,p,?_,fun U x => h U x (Finset.mem_univ _)⟩
  rintro x y ⟨e,m⟩
  exact b _ _ ⟨e,congrArg (Sym2.map Sum.inl) m⟩

end
end Xu.UGraph.Representation
