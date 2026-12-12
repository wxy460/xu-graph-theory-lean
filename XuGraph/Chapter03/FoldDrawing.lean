import XuGraph.Chapter03.SplitDrawing
import XuGraph.Chapter03.Gluing

namespace Xu.UGraph
open Set unitInterval Pieces
open scoped Classical
noncomputable section
variable {V E X : Type*} [TopologicalSpace X] {G : UGraph V E} {S : Set E}

namespace Representation
variable (T : (G.subdivide S).Representation X)

def alongParts := T.oriented (G.partStart S) (G.partFinish S) (fun _ => rfl)

def foldPath (e : E) : Path (T.point (.inl (G.startAt e))) (T.point (.inl (G.finishAt e))) :=
  if h : e ∈ S then
    (T.alongParts.curve (.inr (⟨e,h⟩,false))).trans (T.alongParts.curve (.inr (⟨e,h⟩,true)))
  else T.alongParts.curve (.inl ⟨e,h⟩)

theorem fold_spec (e : E) (t : I) (h : t ∈ Ioo (0 : I) 1) :
    (∃ a : ↥S, a.val = e ∧ t = mid ∧ T.foldPath e t = T.point (.inr a)) ∨
    ∃ (i : Pieces S) (u : I), original i = e ∧ param i u = t ∧ u ∈ Ioo (0 : I) 1 ∧
      T.foldPath e t = T.alongParts.curve i u := by
  by_cases k : e ∈ S
  · let a : ↥S := ⟨e,k⟩
    change 0 < t.val ∧ t.val < 1 at h
    have eq := Path.trans_apply (T.alongParts.curve (.inr (a,false)))
      (T.alongParts.curve (.inr (a,true))) t
    rw [foldPath,dif_pos k];erw [eq]
    split
    next ht =>
      rcases ht.eq_or_lt with m|m
      · left
        refine ⟨a,rfl,Subtype.ext m,?_⟩
        convert (T.alongParts.curve (.inr (a,false))).target using 2
        apply Subtype.ext
        change 2 * t.val = 1
        linarith
      right
      let u : I := ⟨2*t.val,by constructor <;> linarith⟩
      refine ⟨.inr (a,false),u,rfl,Subtype.ext ?_,?_,rfl⟩
      · rw [param_front];simp [u]
      change 0 < 2*t.val ∧ 2*t.val < 1
      constructor <;> linarith
    next ht =>
      right
      let u : I := ⟨2*t.val-1,by constructor <;> linarith⟩
      refine ⟨.inr (a,true),u,rfl,Subtype.ext ?_,?_,rfl⟩
      · rw [param_back];dsimp [u];ring
      change 0 < 2*t.val-1 ∧ 2*t.val-1 < 1
      constructor <;> linarith
  right
  refine ⟨.inl ⟨e,k⟩,t,rfl,param_whole _ _,h,?_⟩
  rw [foldPath,dif_neg k];rfl

theorem fold_avoids (e : E) (t : I) (h : t ∈ Ioo (0 : I) 1) (v : V) :
    T.foldPath e t ≠ T.point (.inl v) := by
  intro m
  rcases T.fold_spec e t h with ⟨a,_,_,k⟩|⟨i,u,_,_,j,k⟩
  · exact Sum.inr_ne_inl (T.point.injective (k.symm.trans m))
  exact T.alongParts.avoids i u j (.inl v) (k.symm.trans m)

theorem fold_unique (e : E) (t : I) (h : t ∈ Ioo (0 : I) 1) (f : E) (u : I)
    (m : T.foldPath e t = T.foldPath f u) : e = f ∧ t = u := by
  rcases split_time u with rfl|rfl|k
  · exact (T.fold_avoids e t h _ (m.trans (T.foldPath f).source)).elim
  · exact (T.fold_avoids e t h _ (m.trans (T.foldPath f).target)).elim
  rcases T.fold_spec e t h with ⟨a,rfl,rfl,l⟩|⟨i,v,rfl,rfl,j,l⟩ <;>
    rcases T.fold_spec f u k with ⟨b,rfl,rfl,p⟩|⟨d,w,rfl,rfl,o,p⟩ <;>
    rw [l,p] at m
  · exact ⟨congrArg Subtype.val (Sum.inr.inj (T.point.injective m)),rfl⟩
  · exact (T.alongParts.avoids d w o (.inr a) m.symm).elim
  · exact (T.alongParts.avoids i v j (.inr b) m).elim
  obtain ⟨rfl,rfl⟩ := T.alongParts.unique i v j d w m
  exact ⟨rfl,rfl⟩

def folded : G.Representation X where
  point := ⟨fun v => T.point (.inl v),fun _ _ e => Sum.inl.inj (T.point.injective e)⟩
  first := G.startAt
  last := G.finishAt
  endpoints := G.at_pair
  curve := T.foldPath
  avoids := T.fold_avoids
  unique := T.fold_unique

theorem folded_sub : T.folded.carrier ⊆ T.carrier := by
  rintro z (⟨v,rfl⟩|m)
  · exact T.vertex_mem (.inl v)
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp m
  change T.foldPath e t ∈ T.carrier
  rcases split_time t with rfl|rfl|h
  · rw [(T.foldPath e).source];exact T.vertex_mem _
  · rw [(T.foldPath e).target];exact T.vertex_mem _
  rcases T.fold_spec e t h with ⟨a,_,_,k⟩|⟨i,u,_,_,_,k⟩
  · rw [k];exact T.vertex_mem _
  rw [k]
  exact T.oriented_sub (G.partStart S) (G.partFinish S) (fun _ => rfl) (T.alongParts.edge_mem i u)

end Representation

theorem embeds_subdivision_iff (G : UGraph V E) (S : Set E) :
    (G.subdivide S).Embeds X ↔ G.Embeds X :=
  ⟨fun ⟨R⟩ => ⟨R.folded⟩,fun ⟨R⟩ => ⟨R.divided S⟩⟩

theorem planar_splitEdge (G : UGraph V E) (e : E) :
    (G.splitEdge e).Planar ↔ G.Planar := G.embeds_subdivision_iff _

end
end Xu.UGraph
