import XuGraph.Chapter03.FaceIdentities
import XuGraph.Chapter01.Boundary

namespace Xu
open Finset
noncomputable section

theorem reciprocal_sum {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]
    (p q : E → A) (d : A → ℕ) (pos : ∀ a, 0 < d a)
    (count : ∀ a, d a = ∑ e, ((if p e = a then 1 else 0) + (if q e = a then 1 else 0))) :
    (∑ e, ((d (p e) : ℚ)⁻¹ + (d (q e) : ℚ)⁻¹)) = Fintype.card A := by
  let term (e : E) (a : A) : ℚ :=
    ((if p e = a then 1 else 0) + (if q e = a then 1 else 0)) * (d a : ℚ)⁻¹
  have steps (e : E) : (d (p e) : ℚ)⁻¹ + (d (q e) : ℚ)⁻¹ = ∑ a, term e a := by
    simp [term,add_mul,ite_mul,sum_add_distrib]
  have unit (a : A) : (∑ e, term e a) = 1 := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) (count a)
    push_cast at h
    have n : (d a : ℚ) ≠ 0 := by exact_mod_cast (pos a).ne'
    unfold term
    rw [← sum_mul,← h,mul_inv_cancel₀ n]
  simp_rw [steps]
  rw [sum_comm]
  simp [unit]

namespace UGraph
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem positive_degrees [DecidableEq V] (c : G.Connected) (m : Nonempty E) (v : V) :
    0 < G.degree v := by
  have touch : ∃ e x, G.ends e = s(v,x) := by
    by_cases a : ∃ y, y ≠ v
    · obtain ⟨y,n⟩ := a
      obtain ⟨e,u,h,x,_,t⟩ := G.connected_iff_cut.mp c {v} (Set.singleton_nonempty _) ⟨y,n⟩
      obtain rfl : u = v := h
      exact ⟨e,x,t⟩
    push Not at a
    obtain ⟨e⟩ := m
    obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
    exact ⟨e,v,by rw [← h];change s(x,y) = _;rw [a x,a y]⟩
  obtain ⟨e,x,h⟩ := touch
  have l := single_le_sum (f := fun i => multiplicity v (G.ends i)) (s := univ)
    (fun _ _ => Nat.zero_le _) (mem_univ e)
  apply lt_of_lt_of_le _ l
  simp [h,multiplicity]

namespace Representation

variable (R : G.PlaneGraph)

theorem positive_face_degrees (m : Nonempty E) (U : R.Face) : 0 < R.faceDegree U := by
  by_cases h : 2 ≤ R.faceCount
  · obtain ⟨_,_,a,b,_⟩ := R.boundary_length h U
    exact a.1.trans_le b
  have a := R.faces_positive
  have one : R.faceCount = 1 := by omega
  have ss := (Nat.card_eq_one_iff_unique.mp one).1
  obtain ⟨e⟩ := m
  have u := R.first_mem e
  rw [ss.elim (R.firstFace e) U] at u
  rw [R.degree_count]
  exact ((R.incidence_pos U e).mpr u).trans_le
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))

theorem reciprocal_faces (m : Nonempty E) :
    (∑ e, ((R.faceDegree (R.firstFace e) : ℚ)⁻¹ +
      (R.faceDegree (R.secondFace e) : ℚ)⁻¹)) = R.faceCount := by
  classical
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  rw [faceCount,Nat.card_eq_fintype_card]
  exact reciprocal_sum _ _ _ (R.positive_face_degrees m) R.degree_count

variable [DecidableEq V]

theorem reciprocal_vertices (c : G.Connected) (m : Nonempty E) :
    (∑ e, ((G.degree (R.first e) : ℚ)⁻¹ + (G.degree (R.last e) : ℚ)⁻¹)) = G.order := by
  apply reciprocal_sum _ _ _ (positive_degrees c m)
  intro v
  apply sum_congr rfl
  intro e _
  rw [← R.endpoints e]
  rfl

def edgeCurvature (e : E) : ℚ :=
  (G.degree (R.first e) : ℚ)⁻¹ + (G.degree (R.last e) : ℚ)⁻¹ +
  ((R.faceDegree (R.firstFace e) : ℚ)⁻¹ + (R.faceDegree (R.secondFace e) : ℚ)⁻¹) - 1

theorem curvature_sum (c : G.Connected) (m : Nonempty E) :
    (∑ e, R.edgeCurvature e) = (G.order : ℚ) + R.faceCount - G.size ∧
    (∑ e, R.edgeCurvature e) = 2 := by
  have a : (∑ e, R.edgeCurvature e) = (G.order : ℚ) + R.faceCount - G.size := by
    simp only [edgeCurvature,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [sum_add_distrib,R.reciprocal_faces m,R.reciprocal_vertices c m]
    rfl
  refine ⟨a,?_⟩
  rw [a,sub_eq_iff_eq_add,add_comm (2 : ℚ)]
  exact_mod_cast R.euler c

end Representation
end UGraph

def singletonMap : singletonGraph.PlaneGraph :=
  ⟨⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩,Empty.elim,Empty.elim,
    fun e => Empty.elim e,fun e => Empty.elim e,fun e => Empty.elim e,fun e => Empty.elim e⟩

theorem empty_curvature : singletonGraph.Connected ∧
    (∑ e, singletonMap.edgeCurvature e) ≠ 2 :=
  ⟨fun x y => by rw [Subsingleton.elim x y],by simp⟩

end
end Xu
