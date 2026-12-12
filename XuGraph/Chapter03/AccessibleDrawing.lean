import XuGraph.Chapter03.AddLoop
import XuGraph.Chapter03.PlaneSubgraph

namespace Xu.UGraph.Representation
open Set Metric unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

def Accessible := ∀ x, RadialAccess R.carrier (R.point x)

theorem Accessible.restrict {R : G.PlaneGraph} (a : R.Accessible) (B : Subgraph G.Inc) :
    (R.restrict B).Accessible :=
  fun x => (a x.val).mono (R.restrict_sub B)

theorem Accessible.erase {R : G.PlaneGraph} (a : R.Accessible) (e : E) :
    (R.erase e).Accessible := fun x => (a x).mono (R.others_sub e)

variable [Finite V] [Finite E]

include R in
theorem prepare_loopless (l : ∀ e, ¬G.Loop e) : ∃ T : G.PlaneGraph, T.Accessible := by
  obtain ⟨D,b⟩ := R.vertex_disks
  have ne := R.end_ne l
  obtain ⟨T,f,_,m⟩ := D.realize_access R.first R.last (fun e => range (R.curve e))
    R.endpoints ne (fun e => ⟨_,mem_closedBall_self (D.pos _).le,_,mem_closedBall_self (D.pos _).le,
      .inr ⟨R.curve e,R.curve_inj (ne e),Subset.rfl⟩⟩) b (fun _ _ _ a => R.free_unique D a)
  refine ⟨T,fun x => (RadialAccess.finite (finite_range T.point)).union ?_⟩
  rw [← f] at m
  exact RadialAccess.all _ (fun e => m e x)

include R in
theorem prepare : ∃ T : G.PlaneGraph, T.Accessible := by
  obtain ⟨T,a⟩ := (R.divided univ).prepare_loopless (G.divided_loopless _ (fun _ _ => trivial))
  exact ⟨T.folded,fun x => (a (.inl x)).mono T.folded_sub⟩

variable {R} {x y : V}

theorem Accessible.wire (a : R.Accessible) (ne : x ≠ y) (U : R.Face)
    (u : R.touches U x) (v : R.touches U y) :
    ∃ p : Path (R.point x) (R.point y), Function.Injective p ∧
      (∀ t ∈ Ioo (0 : I) 1, p t ∉ R.carrier) ∧ ∀ z, RadialAccess (range p) (R.point z) := by
  have o := U.isOpen R.compact.isClosed
  obtain ⟨b,h,l⟩ := (a x).access o u
  obtain ⟨c,k,r⟩ := (a y).access o v
  obtain ⟨M,m,j,t⟩ : ∃ M : Set ℂ, IsCompact M ∧ M ⊆ U.points ∧ ArcJoin M b c := by
    rcases ArcJoin.inside U.connected.isPreconnected o h k with e|⟨p,i,d⟩
    · subst c
      exact ⟨{b},isCompact_singleton,singleton_subset_iff.mpr h,.inl rfl⟩
    exact ⟨range p,isCompact_range p.continuous,d,.inr ⟨p,i,Subset.rfl⟩⟩
  let A := segment ℝ (R.point x) b ∪ M ∪ segment ℝ (R.point y) c
  have left : ArcJoin A (R.point x) b := ArcJoin.line (subset_union_left.trans subset_union_left)
  have right : ArcJoin A (R.point y) c := ArcJoin.line subset_union_right
  have mid : ArcJoin A b c := t.mono (subset_union_right.trans subset_union_left)
  obtain ⟨p,i,s⟩ := ((left.trans mid).trans right.symm).take (R.point.injective.ne ne)
  refine ⟨p,i,?_,fun z => ?_⟩
  · intro d n q
    rcases s (mem_range_self d) with (g|g)|g
    · exact n.1.ne' (i ((l _ g q).trans p.source.symm))
    · exact U.outside (j g) q
    exact n.2.ne (i ((r _ g q).trans p.target.symm))
  have w : RadialAccess M (R.point z) :=
    RadialAccess.of_closed m.isClosed (fun e => U.outside (j e) (R.vertex_mem z))
  exact (((RadialAccess.line _ _ _).union w).union (RadialAccess.line _ _ _)).mono s

theorem Accessible.insert (a : R.Accessible) (ne : x ≠ y) (U : R.Face)
    (u : R.touches U x) (v : R.touches U y) :
    ∃ T : (G.addEdge x y).PlaneGraph, T.Accessible ∧ T.point = R.point ∧
      R.carrier ⊆ T.carrier ∧ T.carrier ⊆ R.carrier ∪ T.openArc none := by
  obtain ⟨p,i,b,w⟩ := a.wire ne U u v
  let T := R.insertPath p b (fun _ _ _ => @i _ _)
  have c : R.carrier ⊆ T.carrier := by
    rintro z (⟨d,rfl⟩|m)
    · exact T.vertex_mem _
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp m
    exact T.edge_mem (some e) t
  have d : T.carrier ⊆ R.carrier ∪ T.openArc none := by
    rintro z (⟨d,rfl⟩|m)
    · exact .inl (R.vertex_mem _)
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp m
    cases e with
    | some e => exact .inl (R.edge_mem e t)
    | none =>
      rcases split_time t with rfl|rfl|k
      · exact .inl (p.source.symm ▸ R.vertex_mem x)
      · exact .inl (p.target.symm ▸ R.vertex_mem y)
      exact .inr ⟨t,k,rfl⟩
  refine ⟨T,fun z => ((a z).union (w z)).mono ?_,rfl,c,d⟩
  exact d.trans (union_subset_union_right _ (image_subset_range _ _))

end
end Xu.UGraph.Representation
