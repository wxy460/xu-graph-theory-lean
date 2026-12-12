import XuGraph.Chapter03.CycleRegions
import XuGraph.Chapter01.Hamilton
import XuGraph.Chapter02.ForestExamples

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {C T : Finset E} [Fintype V]

def HamiltonEdges (G : UGraph V E) (C : Finset E) :=
  Chain.CycleEdges G.step C ∧ C.card = G.order

theorem hamilton_edges_iff : Chain.Hamiltonian G.step ↔ ∃ C, G.HamiltonEdges C := by
  constructor
  · rintro ⟨x,p,h⟩
    refine ⟨p.edges.toFinset,⟨x,p,h.1,fun _ => List.mem_toFinset⟩,?_⟩
    rw [List.toFinset_card_of_nodup h.1.2.2]
    exact h.length_eq
  rintro ⟨A,⟨x,p,h,m⟩,l⟩
  have e : A = p.edges.toFinset := by ext i; rw [List.mem_toFinset,m]
  rw [e,List.toFinset_card_of_nodup h.2.2] at l
  exact ⟨x,p,Chain.HamiltonCycle.of_length h l⟩

namespace Representation
variable (R : G.PlaneGraph)

theorem across (c : Chain.CycleEdges G.step C) {W B : (R.onEdges C).Face} (n : B ≠ W)
    (Z : (R.onEdges C).Face) : Z = W ∨ Z = B := by
  obtain ⟨A,_,h⟩ := (Nat.card_eq_two_iff' W).mp (R.cycle_regions c)
  by_cases z : Z = W
  · exact .inl z
  exact .inr ((h Z z).trans (h B n).symm)

include R in
theorem region_connected (h : G.HamiltonEdges C) (s : C ⊆ T) : (G.onEdges T).Connected := by
  have a := (R.onEdges C).euler_components
  rw [R.cycle_regions h.1] at a
  change G.order + 2 = Fintype.card ↥C + _ + 1 at a
  rw [Fintype.card_coe,h.2] at a
  have b := G.components_on s
  have d := (G.onEdges T).components_pos
  exact (G.onEdges T).connected_iff_one.mpr (by omega)

omit [Fintype V] in
theorem projection_trans (s : C ⊆ T) (U : R.Face) :
    (R.projection T U).parent (R.carrier_on_mono s) = R.projection C U :=
  Region.parent_eq _ _ (R.in_projection T U U.anchor_mem) (R.in_projection C U U.anchor_mem)

variable [Fintype E]

def sideEdges {C : Finset E} (W : (R.onEdges C).Face) :=
  univ.filter (fun e => e ∉ C ∧ R.projection C (R.firstFace e) = W)

theorem sideEdges_iff (W : (R.onEdges C).Face) (e : E) :
    e ∈ R.sideEdges W ↔ e ∉ C ∧ R.openArc e ⊆ W.points := by
  rw [sideEdges,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨n,a⟩
    exact ⟨n,a ▸ R.arc_in_projection n (R.first_mem _)⟩
  rintro ⟨n,i⟩
  obtain ⟨z,m⟩ := R.arc_nonempty e
  exact ⟨n,Region.eq_of_mem _ _ (R.arc_in_projection n (R.first_mem e) m) (i m)⟩

theorem side_disjoint (W : (R.onEdges C).Face) : Disjoint C (R.sideEdges W) :=
  disjoint_left.mpr fun e a b => ((R.sideEdges_iff W e).mp b).1 a

theorem side_unchanged {W : (R.onEdges C).Face} {U : R.Face} (s : C ⊆ T)
    (k : R.sideEdges W ⊆ T) (u : R.projection C U = W) :
    U.points = (R.projection T U).points := by
  apply U.unchanged (R.carrier_on T) _ rfl
  intro z m a
  have b : z ∉ (R.onEdges T).carrier := (R.projection T U).outside m
  have w := (R.projection T U).subset_parent (R.carrier_on_mono s) m
  rw [R.projection_trans s,u] at w
  rcases a with l|l
  · exact b (.inl l)
  obtain ⟨e,t,rfl⟩ := Set.mem_iUnion.mp l
  have n : e ∉ T := fun v => b ((R.onEdges T).edge_mem ⟨e,v⟩ t)
  have v : e ∉ C := fun v => n (s v)
  rcases split_time t with rfl|rfl|i
  · exact b (.inl ⟨_,(R.curve e).source.symm⟩)
  · exact b (.inl ⟨_,(R.curve e).target.symm⟩)
  exact n (k (mem_filter.mpr ⟨mem_univ _,v,Region.eq_of_mem _ _
    (R.arc_in_projection v (R.first_mem e) ⟨_,i,rfl⟩) w⟩))

variable [Fintype R.Face]

def sideFaces {C : Finset E} (W : (R.onEdges C).Face) :=
  univ.filter (fun U => R.projection C U = W)

theorem side_faces_le (h : G.HamiltonEdges C) {W B : (R.onEdges C).Face} (n : B ≠ W) :
    (R.sideFaces W).card ≤ (R.sideEdges W).card + 1 := by
  let T := C ∪ R.sideEdges W
  have s : C ⊆ T := subset_union_left
  have k : R.sideEdges W ⊆ T := subset_union_right
  have j : Set.InjOn (R.projection T) ↑(R.sideFaces W) := by
    intro U hu A ha e
    have f := R.side_unchanged s k (mem_filter.mp hu).2
    have g := R.side_unchanged s k (mem_filter.mp ha).2
    rw [e] at f
    exact Region.ext (f.trans g.symm)
  obtain ⟨U,u⟩ := R.projection_surj C B
  have out : R.projection T U ∉ (R.sideFaces W).image (R.projection T) := by
    intro m
    obtain ⟨A,a,l⟩ := mem_image.mp m
    have f := R.projection_trans s A
    rw [l,R.projection_trans s,u] at f
    exact n (f.trans (mem_filter.mp a).2)
  letI := (R.onEdges T).faces_finite
  letI := Fintype.ofFinite (R.onEdges T).Face
  have b := card_le_univ (insert (R.projection T U) ((R.sideFaces W).image (R.projection T)))
  rw [card_insert_of_notMem out,card_image_of_injOn j,← Nat.card_eq_fintype_card] at b
  have a := (R.onEdges T).euler (R.region_connected h s)
  change G.order + Nat.card (R.onEdges T).Face = Fintype.card ↥T + 2 at a
  rw [Fintype.card_coe,show T.card = C.card + (R.sideEdges W).card from
    card_union_of_disjoint (R.side_disjoint W),h.2] at a
  omega

theorem side_partition (c : Chain.CycleEdges G.step C) {W B : (R.onEdges C).Face} (n : B ≠ W) :
    (R.sideFaces W).card + (R.sideFaces B).card = R.faceCount ∧
    (R.sideEdges W).card + (R.sideEdges B).card + C.card = G.size := by
  have eq (Z : (R.onEdges C).Face) : Z = B ↔ Z ≠ W :=
    ⟨fun a => a.symm ▸ n,fun l => (R.across c n Z).resolve_left l⟩
  constructor
  · rw [sideFaces,sideFaces]
    simp only [eq,card_filter_add_card_filter_not,card_univ,faceCount,Nat.card_eq_fintype_card]
  have d : Disjoint (R.sideEdges W) (R.sideEdges B) :=
    disjoint_left.mpr fun _ a b => n ((mem_filter.mp b).2.2.symm.trans (mem_filter.mp a).2.2)
  have u : R.sideEdges W ∪ R.sideEdges B = univ \ C := by
    ext e
    simp only [mem_union,sideEdges,mem_filter,mem_univ,true_and,mem_sdiff,eq]
    tauto
  rw [← card_union_of_disjoint d,u,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  rfl

theorem side_faces (h : G.HamiltonEdges C) (W : (R.onEdges C).Face) :
    (R.sideFaces W).card = (R.sideEdges W).card + 1 := by
  obtain ⟨B,n,_⟩ := (Nat.card_eq_two_iff' W).mp (R.cycle_regions h.1)
  have a := R.side_faces_le h n
  have b := R.side_faces_le h (Ne.symm n)
  obtain ⟨t,k⟩ := R.side_partition h.1 n
  rw [h.2] at k
  have l := G.components_pos
  have e := R.euler_components
  omega

end Representation
end
end Xu.UGraph
