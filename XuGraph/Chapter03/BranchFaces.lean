import XuGraph.Chapter03.StarExtension
import XuGraph.Chapter03.BranchPaths

namespace Xu.UGraph.Representation
open Set unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) (H : Subgraph G.Inc)
variable {x y : V} {e f : E}

theorem excluded_vertex (n : x ∉ H.verts) : R.point x ∉ (R.restrict H).carrier := by
  rintro (⟨a,p⟩|m)
  · exact n (R.point.injective (show R.point a.val = R.point x from p) ▸ a.property)
  obtain ⟨i,h⟩ := mem_iUnion.mp m
  apply n
  apply H.closed i.property
  rw [Inc,← R.endpoints,Sym2.mem_iff]
  exact R.range_at h

theorem excluded_arc (n : e ∉ H.edges) : R.openArc e ⊆ (R.restrict H).carrierᶜ := by
  intro z a b
  apply R.arc_out e a
  rcases b with ⟨v,rfl⟩|w
  · exact .inl ⟨v.val,rfl⟩
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp w
  exact R.in_others _ (show i.val ≠ e from fun h => n (h ▸ i.property)) t

def arcRegion (n : e ∉ H.edges) : (R.restrict H).Face :=
  Region.atPoint (R.excluded_arc H n (R.arc_nonempty e).choose_spec)

theorem inside_arcRegion (n : e ∉ H.edges) :
    R.openArc e ⊆ (R.arcRegion H n).points :=
  (R.arcRegion H n).maximal (isPreconnected_Ioo.image _ (R.curve e).continuous.continuousOn)
    (R.excluded_arc H n) (R.arc_nonempty e).choose_spec (Region.contains _)

theorem arcRegion_end (n : e ∉ H.edges) (a : G.Inc e x) :
    R.point x ∈ closure (R.arcRegion H n).points := by
  have h : closure (Ioo (0 : I) 1) ⊆ (R.curve e) ⁻¹' closure (R.arcRegion H n).points :=
    closure_minimal (fun t i => subset_closure (R.inside_arcRegion H n ⟨t,i,rfl⟩))
      (isClosed_closure.preimage (R.curve e).continuous)
  rw [closure_Ioo zero_lt_one.ne] at h
  rw [Inc,← R.endpoints,Sym2.mem_iff] at a
  rcases a with rfl|rfl
  · rw [← (R.curve e).source]
    exact h (left_mem_Icc.mpr zero_le_one)
  rw [← (R.curve e).target]
  exact h (right_mem_Icc.mpr zero_le_one)

variable [Finite V] [Finite E]

theorem region_of_excluded (n : x ∉ H.verts) (a : G.Inc e x) (m : e ∉ H.edges) :
    R.point x ∈ (R.arcRegion H m).points :=
  (R.arcRegion H m).closure_out (R.restrict H).compact.isClosed (R.arcRegion_end H m a)
    (R.excluded_vertex H n)

theorem branch_face_eq (r : Relation.ReflTransGen (G.outsideStep H) e f)
    (a : e ∉ H.edges) (b : f ∉ H.edges) : R.arcRegion H a = R.arcRegion H b := by
  induction r with
  | refl => rfl
  | @tail d f _ t ih =>
    have c := t.left
    obtain ⟨x,n,i,j⟩ := t
    exact (ih c).trans (Region.eq_of_mem _ _ (R.region_of_excluded H n i c)
      (R.region_of_excluded H n j b))

theorem branch_in_face {B : Subgraph G.Inc} (b : G.IsBranch H B) :
    ∃ U : (R.restrict H).Face, (∀ e ∈ B.edges, R.openArc e ⊆ U.points) ∧
      (∀ v ∈ B.verts, v ∉ H.verts → R.point v ∈ U.points) ∧
      ∀ v : H.verts, v.val ∈ G.contact H B → (R.restrict H).touches U v := by
  obtain ⟨a,rfl⟩ := b
  refine ⟨R.arcRegion H a.property,?_,?_,?_⟩
  · intro d h
    rw [R.branch_face_eq H h a.property (branch_out h)]
    exact R.inside_arcRegion H _
  · rintro v ⟨d,h,i⟩ n
    rw [R.branch_face_eq H h a.property (branch_out (G := G) (H := H) (a := a) h)]
    exact R.region_of_excluded H n i _
  rintro v ⟨⟨d,h,i⟩,_⟩
  rw [R.branch_face_eq H h a.property (branch_out (G := G) (H := H) (a := a) h)]
  exact R.arcRegion_end H _ i

theorem neighbors_on_face (n : x ∉ H.verts) :
    ∃ U : (R.restrict H).Face, R.point x ∈ U.points ∧
      ∀ v : H.verts, G.Adj x v.val → (R.restrict H).touches U v := by
  let U : (R.restrict H).Face := Region.atPoint (R.excluded_vertex H n)
  have p : R.point x ∈ U.points := Region.contains _
  refine ⟨U,p,?_⟩
  rintro v ⟨e,h⟩
  have i : G.Inc e x := by simp [Inc,h]
  have m : e ∉ H.edges := fun k => n (H.closed k i)
  rw [U.eq_of_mem _ p (R.region_of_excluded H n i m)]
  exact R.arcRegion_end H m (x := v.val) (by simp [Inc,h])

end
end Xu.UGraph.Representation
