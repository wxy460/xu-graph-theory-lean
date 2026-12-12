import XuGraph.Chapter03.SideCounts

namespace Xu.UGraph.Representation
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) {C : Finset E}
  [Fintype V] [Fintype E]

theorem face_degree_two (l : ∀ e, ¬G.Loop e) (a : 2 ≤ R.faceCount) (U : R.Face) :
    2 ≤ R.faceDegree U := by
  obtain ⟨x,p,h,b,_⟩ := R.boundary_length a U
  have v := h.1
  by_contra! k
  have e : p.length = 1 := by omega
  cases p with
  | nil => contradiction
  | @cons _ y _ i m q =>
    have z := q.zero_endpoints (Nat.succ.inj e)
    subst y
    exact l i (by rw [Loop,m];rfl)

theorem contains_cycle (c : Chain.CycleEdges G.step C) : 2 ≤ R.faceCount := by
  obtain ⟨x,p,h,_⟩ := c
  exact R.cycle_iff_faces.mp ⟨_,_,p,h,rfl⟩

variable [Fintype R.Face]

theorem side_incidence (c : Chain.CycleEdges G.step C) (W : (R.onEdges C).Face) (e : E) :
    (∑ U ∈ R.sideFaces W, R.incidence U e) =
      (if e ∈ C then 1 else 0) + 2 * (if e ∈ R.sideEdges W then 1 else 0) := by
  simp only [incidence,sum_add_distrib,sum_ite_eq,sideFaces,sideEdges,mem_filter,
    mem_univ,true_and]
  by_cases a : e ∈ C
  · have d := (R.projection_diff c e).mpr a
    rcases R.across c d W with n|n
    · subst W; simp [a,d]
    subst W; simp [a,Ne.symm d]
  rw [R.projection_same a]
  by_cases b : R.projection C (R.secondFace e) = W <;> simp [a,b]

theorem side_degree_sum (h : G.HamiltonEdges C) (W : (R.onEdges C).Face) :
    (∑ U ∈ R.sideFaces W, R.faceDegree U) = 2 * (R.sideEdges W).card + G.order := by
  simp only [R.degree_count,sum_comm (s := R.sideFaces W),R.side_incidence h.1,
    sum_add_distrib,← Finset.mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,h.2]
  omega

theorem side_weight (h : G.HamiltonEdges C) (W : (R.onEdges C).Face) :
    (∑ U ∈ R.sideFaces W, ((R.faceDegree U : ℤ) - 2)) = (G.order : ℤ) - 2 := by
  rw [sum_sub_distrib,← Nat.cast_sum,R.side_degree_sum h,sum_const,nsmul_eq_mul,R.side_faces h]
  omega

theorem hamilton_face_bound (h : G.HamiltonEdges C) (l : ∀ e, ¬G.Loop e) (U : R.Face) :
    R.faceDegree U ∈ Icc 1 G.order := by
  have a := R.face_degree_two l (R.contains_cycle h.1)
  have m : U ∈ R.sideFaces (R.projection C U) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have b := single_le_sum (f := fun B => (R.faceDegree B : ℤ) - 2)
    (fun B _ => sub_nonneg.mpr (by exact_mod_cast a B)) m
  dsimp only at b
  rw [R.side_weight h] at b
  exact mem_Icc.mpr ⟨le_trans (by decide) (a U),by omega⟩

def sideClass {C : Finset E} (W : (R.onEdges C).Face) (i : ℕ) :=
  ((R.sideFaces W).filter fun U => R.faceDegree U = i).card

theorem class_count (h : G.HamiltonEdges C) (l : ∀ e, ¬G.Loop e) (W : (R.onEdges C).Face) :
    ∑ i ∈ Icc 1 G.order, R.sideClass W i = (R.sideEdges W).card + 1 := by
  rw [← R.side_faces h W]
  exact (card_eq_sum_card_fiberwise (f := R.faceDegree)
    (fun U _ => R.hamilton_face_bound h l U)).symm

theorem class_degree (h : G.HamiltonEdges C) (l : ∀ e, ¬G.Loop e) (W : (R.onEdges C).Face) :
    ∑ i ∈ Icc 1 G.order, i * R.sideClass W i = 2 * (R.sideEdges W).card + G.order := by
  rw [← R.side_degree_sum h W,← sum_fiberwise_of_maps_to (g := R.faceDegree)
    (fun U _ => R.hamilton_face_bound h l U)]
  apply sum_congr rfl
  intro i _
  rw [sum_congr (g := fun _ => i) rfl (fun _ m => (mem_filter.mp m).2),sum_const,
    smul_eq_mul,mul_comm]
  rfl

theorem class_weight (h : G.HamiltonEdges C) (l : ∀ e, ¬G.Loop e) (W : (R.onEdges C).Face) :
    ∑ i ∈ Icc 1 G.order, (i - 2 : ℤ) * R.sideClass W i = (G.order : ℤ) - 2 := by
  simp only [sub_mul,sum_sub_distrib,← Nat.cast_mul,← Nat.cast_sum,← Finset.mul_sum,
    R.class_count h l,R.class_degree h l]
  omega

theorem grinberg (h : G.HamiltonEdges C) (l : ∀ e, ¬G.Loop e)
    {W : (R.onEdges C).Face} (_n : W ≠ (R.onEdges C).exterior) :
    ∑ i ∈ Icc 1 G.order, (i - 2 : ℤ) *
      ((R.sideClass W i : ℤ) - R.sideClass (R.onEdges C).exterior i) = 0 := by
  simp only [mul_sub,sum_sub_distrib,R.class_weight h l,sub_self]

end
end Xu.UGraph.Representation
