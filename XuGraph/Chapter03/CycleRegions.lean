import XuGraph.Chapter03.OuterFace
import XuGraph.Chapter02.VectorSupport

namespace Xu.UGraph
open Set unitInterval
open scoped Classical
noncomputable section
variable {V E : Type*} (G : UGraph V E) {C T : Finset E}

theorem cycle_subset_eq (c : Chain.CycleEdges G.step C) (sub : T ⊆ C)
    (t : Chain.CycleEdges G.step T) : T = C := by
  obtain ⟨e,m⟩ := t.nonempty
  exact (G.cycle_minimal c (sub m)).2.2 T sub (G.cycle_degree t).1 m

theorem cycle_erase_forest (c : Chain.CycleEdges G.step C) {e : E} (m : e ∈ C) :
    (G.onEdges (C.erase e)).Forest := by
  apply G.forest_no_cycle.mpr
  intro B sub t
  have eq := G.cycle_subset_eq c (sub.trans (Finset.erase_subset _ _)) t
  exact Finset.notMem_erase _ _ (sub (eq.symm ▸ m))

theorem components_on [Finite V] (h : C ⊆ T) :
    (G.onEdges T).components ≤ (G.onEdges C).components := by
  let f : Quotient (G.onEdges C).related → Quotient (G.onEdges T).related := Quotient.map id
    (fun _ _ k => Relation.ReflTransGen.mono (r := (G.onEdges C).Adj) (p := (G.onEdges T).Adj)
      (fun _ _ ⟨a,ha⟩ => ⟨⟨a.val,h a.property⟩,ha⟩) k)
  apply Nat.card_le_card_of_surjective f
  intro v
  induction v using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk (G.onEdges C).related x,rfl⟩

namespace Representation
variable {G} (R : G.PlaneGraph)

theorem carrier_on_mono (s : C ⊆ T) : (R.onEdges C).carrier ⊆ (R.onEdges T).carrier := by
  rintro z (p|p)
  · exact .inl p
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp p
  exact (R.onEdges T).edge_mem ⟨e.val,s e.property⟩ t

theorem carrier_on (C : Finset E) : (R.onEdges C).carrier ⊆ R.carrier := by
  rintro z (p|p)
  · exact .inl p
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp p
  exact R.edge_mem e.val t

def projection (C : Finset E) (U : R.Face) : (R.onEdges C).Face := U.parent (R.carrier_on C)

theorem in_projection (C : Finset E) (U : R.Face) : U.points ⊆ (R.projection C U).points :=
  U.subset_parent _

theorem arc_out_on {e : E} (n : e ∉ C) : R.openArc e ⊆ (R.onEdges C).carrierᶜ := by
  intro z a b
  apply R.arc_out e a
  rcases b with v|w
  · exact .inl v
  obtain ⟨f,t,rfl⟩ := mem_iUnion.mp w
  exact R.in_others _ (show f.val ≠ e from fun h => n (h ▸ f.property)) t

variable [Fintype V]

theorem cycle_regions (c : Chain.CycleEdges G.step C) : (R.onEdges C).faceCount = 2 := by
  obtain ⟨e,m⟩ := c.nonempty
  have pos := (R.onEdges C).faces_positive
  have n : (R.onEdges C).faceCount ≠ 1 :=
    fun a => G.forest_no_cycle.mp ((R.onEdges C).forest_iff_one.mpr a) C (by rfl) c
  have k := (G.onEdges (C.erase e)).forest_size.mp (G.cycle_erase_forest c m)
  have h := (R.onEdges C).euler_components
  have b := G.components_on (Finset.erase_subset e C)
  change Fintype.card ↥(C.erase e) + _ = G.order at k
  change G.order + _ = Fintype.card ↥C + _ + 1 at h
  rw [Fintype.card_coe,Finset.card_erase_of_mem m] at k
  rw [Fintype.card_coe] at h
  omega

theorem interior_unique (c : Chain.CycleEdges G.step C) :
    ∃! W : (R.onEdges C).Face, W ≠ (R.onEdges C).exterior :=
  (Nat.card_eq_two_iff' _).mp (R.cycle_regions c)

theorem arc_in_projection {e : E} (n : e ∉ C) {U : R.Face} (u : e ∈ R.boundary U) :
    R.openArc e ⊆ (R.projection C U).points := by
  obtain ⟨t,ht,h⟩ := u
  have p : R.curve e t ∈ R.openArc e := ⟨t,ht,rfl⟩
  exact (R.projection C U).maximal (isPreconnected_Ioo.image _ (R.curve e).continuous.continuousOn)
    (R.arc_out_on n) p ((R.projection C U).closure_out (R.onEdges C).compact.isClosed
      (closure_mono (R.in_projection C U) h.1) (R.arc_out_on n p))

variable [Fintype E]

theorem projection_surj (C : Finset E) : Function.Surjective (R.projection C) :=
  R.parent_surjective (R.onEdges C).compact.isClosed (R.carrier_on C)

theorem projection_same {e : E} (n : e ∉ C) :
    R.projection C (R.firstFace e) = R.projection C (R.secondFace e) := by
  obtain ⟨z,m⟩ := R.arc_nonempty e
  exact Region.eq_of_mem _ _ (R.arc_in_projection n (R.first_mem e) m)
    (R.arc_in_projection n (R.second_mem e) m)

theorem projection_diff (c : Chain.CycleEdges G.step C) (e : E) :
    R.projection C (R.firstFace e) ≠ R.projection C (R.secondFace e) ↔ e ∈ C := by
  refine ⟨fun d => by_contra fun n => d (R.projection_same n),fun m eq => ?_⟩
  let W := (R.onEdges C).exterior
  obtain ⟨B,ne,_⟩ := R.interior_unique c
  obtain ⟨U,a⟩ := R.projection_surj C B
  obtain ⟨U',b⟩ := R.projection_surj C W
  let f : R.Face → ℚ := fun F => if R.projection C F = W then 0 else 1
  have d : f U ≠ f U' := by simp only [f,a,b,if_neg (show B ≠ W from ne),ite_true,ne_eq,one_ne_zero,not_false_eq_true]
  obtain ⟨T,s,t⟩ := R.potential_cycle (F := C.erase e) f d (by
    intro i h
    by_cases p : i = e
    · subst i; simp only [f,eq]
    have k : i ∉ C := fun l => h (Finset.mem_erase.mpr ⟨p,l⟩)
    simp only [f,R.projection_same k])
  exact G.forest_no_cycle.mp (G.cycle_erase_forest c m) T s t

theorem inside_outside (c : Chain.CycleEdges G.step C) :
    ∃ W : (R.onEdges C).Face, W ≠ (R.onEdges C).exterior ∧
      (∃ U : R.Face, U.points ⊆ W.points) ∧
      (∃ U : R.Face, U.points ⊆ (R.onEdges C).exterior.points) ∧
      ∀ U : R.Face, U.points ⊆ W.points ∨ U.points ⊆ (R.onEdges C).exterior.points := by
  obtain ⟨W,n,k⟩ := R.interior_unique c
  obtain ⟨U,a⟩ := R.projection_surj C W
  obtain ⟨B,b⟩ := R.projection_surj C (R.onEdges C).exterior
  refine ⟨W,n,⟨U,a ▸ R.in_projection C U⟩,⟨B,?_⟩,fun A => ?_⟩
  · simpa only [b] using R.in_projection C B
  have l := R.in_projection C A
  by_cases j : R.projection C A = (R.onEdges C).exterior
  · exact .inr (j ▸ l)
  exact .inl ((k _ j) ▸ l)

end Representation
end
end Xu.UGraph
