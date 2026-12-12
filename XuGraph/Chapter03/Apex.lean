import XuGraph.Chapter03.PreserveFaces
import XuGraph.Chapter03.SmoothVertex
import XuGraph.Chapter03.OuterFace

namespace Xu.UGraph
open Set
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

def withPoint (G : UGraph V E) : UGraph (Option V) E :=
  ⟨⟨none⟩,fun e => (G.ends e).map some⟩

def apex (G : UGraph V E) : UGraph (Option V) (E ⊕ V) :=
  ⟨⟨none⟩,Sum.elim G.withPoint.ends (fun v => s(none,some v))⟩

theorem apex_link (G : UGraph V E) (v : V) : G.apex.Adj none (some v) :=
  ⟨.inr v,rfl⟩

theorem apex_adj (G : UGraph V E) (x y : V) :
    G.apex.Adj (some x) (some y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨e|v,h⟩
    · exact ⟨e,Sym2.map.injective (show Function.Injective (@some V) from fun _ _ p => Option.some.inj p) h⟩
    simp [apex] at h
  rintro ⟨e,h⟩
  exact ⟨.inl e,congrArg (Sym2.map some) h⟩

theorem apex_simple (s : G.Simple) : G.apex.Simple := by
  constructor
  · rintro (e|x)
    · change ¬ ((G.ends e).map some).IsDiag
      rw [← G.at_pair,Sym2.map_mk,Sym2.mk_isDiag_iff]
      exact fun h => s.1 e (by rw [Loop,← G.at_pair,Sym2.mk_isDiag_iff]; exact Option.some.inj h)
    simp [Loop,apex]
  rintro (e|x) (f|y) h
  · exact congrArg Sum.inl (s.2 (Sym2.map.injective (show Function.Injective (@some V) from fun _ _ p => Option.some.inj p) h))
  · simp [apex,withPoint,← G.at_pair e] at h
  · simp [apex,withPoint,← G.at_pair f] at h
  simpa [apex] using h

namespace Representation
noncomputable section
variable (R : G.PlaneGraph) (U : R.Face)

def markPoint : Option V ↪ ℂ where
  toFun x := x.elim U.anchor R.point
  inj' := by
    rintro (_|x) (_|y) h
    · rfl
    · exact (U.anchor_out ((show U.anchor = R.point y from h).symm ▸ R.vertex_mem y)).elim
    · exact (U.anchor_out ((show R.point x = U.anchor from h) ▸ R.vertex_mem x)).elim
    exact congrArg some (R.point.injective h)

def marked : G.withPoint.PlaneGraph where
  point := R.markPoint U
  first e := some (R.first e)
  last e := some (R.last e)
  endpoints e := congrArg (Sym2.map some) (R.endpoints e)
  curve e := R.curve e
  avoids e t i := by
    rintro (_|x) h
    · exact U.anchor_out ((show R.curve e t = U.anchor from h) ▸ R.edge_mem _ _)
    exact R.avoids _ _ i x h
  unique := R.unique

theorem marked_set : (R.marked U).carrier = {U.anchor} ∪ R.carrier := by
  apply Subset.antisymm
  · rintro z (⟨_|v,rfl⟩|h)
    · exact .inl rfl
    · exact .inr (R.vertex_mem v)
    exact .inr (.inr h)
  rintro z (h|⟨v,rfl⟩|h)
  · exact .inl ⟨none,(show z = U.anchor from h).symm⟩
  · exact (R.marked U).vertex_mem (some v)
  exact .inr h

variable {R} [Finite V] [Finite E]

theorem Accessible.marked {U : R.Face} (a : R.Accessible) : (R.marked U).Accessible := by
  intro x
  rw [R.marked_set]
  apply (RadialAccess.singleton _ _).union
  cases x with
  | none => exact RadialAccess.of_closed R.compact.isClosed U.anchor_out
  | some x => exact a x

theorem mark_share {U : R.Face} {x : V} (m : R.touches U x) :
    (R.marked U).share none (some x) := by
  apply (R.marked U).share_subface (U := U) R.compact.isClosed _
    (subset_closure U.anchor_mem) m
  · intro z n b
    rw [R.marked_set] at n
    exact .inl (n.resolve_right b)
  rw [R.marked_set]; exact subset_union_right

theorem apex_planar {R : G.PlaneGraph} (U : R.Face) (h : ∀ x, R.touches U x) :
    G.apex.Planar := by
  obtain ⟨T,a,_,f⟩ := R.prepare_faces
  obtain ⟨W,t⟩ := f U
  apply Planar.of_star (a.marked (U := W)) none (Function.Embedding.refl _)
  rintro (_|x) (_|y) n m
  · exact (n rfl).elim
  · exact .inr ⟨.inl rfl,mark_share (t y (h y))⟩
  · exact .inr ⟨.inr rfl,(mark_share (t x (h x))).symm⟩
  obtain ⟨e,p⟩ := (G.apex_adj x y).mp m
  exact .inl ⟨e,congrArg (Sym2.map some) p⟩

end
end Representation

end Xu.UGraph
