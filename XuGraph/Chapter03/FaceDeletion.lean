import XuGraph.Chapter03.TreeFaces

namespace Xu
open Set unitInterval Topology
noncomputable section
namespace Region
variable {K L : Set ℂ} (U : Region K) (h : L ⊆ K)

def parent : Region L := atPoint (fun n => U.anchor_out (h n))

theorem subset_parent : U.points ⊆ (U.parent h).points :=
  (U.parent h).maximal U.connected.isPreconnected
    (U.outside.trans (compl_subset_compl.mpr h)) U.anchor_mem (contains _)

theorem parent_eq {W : Region L} {z : ℂ} (u : z ∈ U.points) (w : z ∈ W.points) :
    U.parent h = W := (U.parent h).eq_of_mem W (U.subset_parent h u) w

theorem unchanged {W : Region L} (n : W.points ⊆ Kᶜ) (e : U.parent h = W) :
    U.points = W.points := by
  subst W
  exact Subset.antisymm (U.subset_parent h) (U.maximal (U.parent h).connected.isPreconnected
    n (U.subset_parent h U.anchor_mem) U.anchor_mem)

end Region

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) (e : E)

def openArc := R.curve e '' Ioo (0 : I) 1

theorem arc_nonempty : (R.openArc e).Nonempty :=
  (nonempty_Ioo.mpr (show (0 : I) < 1 from zero_lt_one)).image _

theorem arc_out : R.openArc e ⊆ (R.others e)ᶜ := by
  rintro _ ⟨t,ht,rfl⟩
  exact R.not_others _ ht

theorem arc_on : R.openArc e ⊆ R.carrier := by
  rintro _ ⟨t,_,rfl⟩
  exact R.edge_mem _ _

theorem arc_or_others : R.carrier ⊆ R.openArc e ∪ R.others e := by
  rintro _ (m|q)
  · exact .inr (.inl m)
  obtain ⟨a,t,rfl⟩ := mem_iUnion.mp q
  by_cases h : a = e
  · subst a
    rcases split_time t with h|h|h
    · subst t
      exact .inr (.inl ⟨_,(R.curve e).source.symm⟩)
    · subst t
      exact .inr (.inl ⟨_,(R.curve e).target.symm⟩)
    exact .inl ⟨t,h,rfl⟩
  exact .inr (R.in_others _ h t)

def merged : (R.erase e).Face :=
  Region.atPoint (R.arc_out e (R.arc_nonempty e).choose_spec)

theorem arc_subset_merged : R.openArc e ⊆ (R.merged e).points :=
  (R.merged e).maximal (isPreconnected_Ioo.image _ (R.curve e).continuous.continuousOn)
    (R.arc_out e) (R.arc_nonempty e).choose_spec (Region.contains _)

theorem unrelated {W : (R.erase e).Face} (n : W ≠ R.merged e) :
    W.points ⊆ R.carrierᶜ := fun _ m h =>
  n (W.eq_of_mem _ m (R.arc_subset_merged e ((R.arc_or_others e h).resolve_right (W.outside m))))

def afterDeletion (U : R.Face) : (R.erase e).Face := U.parent (R.others_sub e)

theorem in_parent (U : R.Face) : U.points ⊆ (R.afterDeletion e U).points :=
  U.subset_parent _

variable [Finite V] [Finite E]

theorem boundary_iff (U : R.Face) : e ∈ R.boundary U ↔ R.afterDeletion e U = R.merged e := by
  constructor
  · rintro ⟨t,ht,h⟩
    have m := (R.afterDeletion e U).closure_out (R.others_compact e).isClosed
      (closure_mono (R.in_parent e U) h.1) (R.not_others e ht)
    exact (R.afterDeletion e U).eq_of_mem _ m (R.arc_subset_merged _ ⟨t,ht,rfl⟩)
  intro he
  have incl := R.in_parent e U
  rw [he] at incl
  by_contra no
  have cl : closure U.points ∩ (R.merged e).points ⊆ U.points := by
    rintro z ⟨m,t⟩
    by_cases n : z ∈ R.carrier
    · obtain ⟨u,hu,rfl⟩ := (R.arc_or_others e n).resolve_right ((R.merged e).outside t)
      exact (no ⟨u,hu,m,fun i => U.outside (interior_subset i) n⟩).elim
    exact U.closure_out R.compact.isClosed m n
  have all := (R.merged e).connected.isPreconnected.subset_of_closure_inter_subset
    (U.isOpen R.compact.isClosed) ⟨_,incl U.anchor_mem,U.anchor_mem⟩ cl
  obtain ⟨z,m⟩ := R.arc_nonempty e
  exact U.outside (all (R.arc_subset_merged _ m)) (R.arc_on _ m)

def unaffected : {U : R.Face // e ∉ R.boundary U} ≃
    {W : (R.erase e).Face // W ≠ R.merged e} := by
  refine Equiv.ofBijective
    (fun U => ⟨R.afterDeletion e U.val,mt (R.boundary_iff e U.val).mpr U.property⟩) ⟨?_,?_⟩
  · intro A B h
    have b := R.unrelated e (mt (R.boundary_iff e B.val).mpr B.property)
    exact Subtype.ext (Region.ext ((A.val.unchanged (R.others_sub e) b
      (congrArg Subtype.val h)).trans (B.val.unchanged (R.others_sub e) b rfl).symm))
  intro W
  have o := R.unrelated e W.property W.val.anchor_mem
  let U : R.Face := Region.atPoint o
  have he : R.afterDeletion e U = W.val :=
    U.parent_eq _ (Region.contains o) W.val.anchor_mem
  exact ⟨⟨U,fun m => W.property (he.symm.trans ((R.boundary_iff e U).mp m))⟩,Subtype.ext he⟩

def incidentCount := Nat.card {U : R.Face // e ∈ R.boundary U}

theorem face_deletion : R.faceCount + 1 = (R.erase e).faceCount + R.incidentCount e := by
  classical
  letI := R.faces_finite
  letI := (R.erase e).faces_finite
  have a := Nat.card_congr (Equiv.sumCompl fun U : R.Face => e ∈ R.boundary U)
  have b := Nat.card_congr (Equiv.sumCompl fun W : (R.erase e).Face => W = R.merged e)
  rw [Nat.card_sum,Nat.card_congr (R.unaffected e)] at a
  rw [Nat.card_sum] at b
  have eq : Nat.card {W : (R.erase e).Face // W = R.merged e} = 1 := by simp
  rw [eq] at b
  unfold faceCount incidentCount
  rw [← a,← b]
  rw [Nat.add_comm _ 1,Nat.add_assoc, Nat.add_comm (Nat.card {U : R.Face // e ∈ R.boundary U})]

end UGraph.Representation
end
end Xu
