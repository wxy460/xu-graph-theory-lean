import XuGraph.Chapter03.IncidentFaces
import XuGraph.Chapter03.Faces

namespace Xu.UGraph.Representation
open Set
open scoped Classical
noncomputable section

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]

theorem sides_exist (e : E) : ∃ a b : R.Face,
    (a = b ↔ G.Bridge e) ∧ ∀ U, e ∈ R.boundary U ↔ U = a ∨ U = b := by
  let S := {U : R.Face | e ∈ R.boundary U}
  have eq : R.incidentCount e = S.ncard := Nat.card_coe_set_eq _
  by_cases h : G.Bridge e
  · obtain ⟨a,ha⟩ := ncard_eq_one.mp (eq.symm.trans ((R.bridge_iff_one e).mp h))
    refine ⟨a,a,iff_of_true rfl h,fun U => ?_⟩
    change U ∈ S ↔ _
    rw [ha,mem_singleton_iff,or_self]
  obtain ⟨a,b,n,he⟩ := ncard_eq_two.mp (eq.symm.trans ((R.nonbridge_iff_two e).mp h))
  refine ⟨a,b,iff_of_false n h,fun U => ?_⟩
  change U ∈ S ↔ _
  rw [he,mem_insert_iff,mem_singleton_iff]

def firstFace (e : E) := (R.sides_exist e).choose
def secondFace (e : E) := (R.sides_exist e).choose_spec.choose

theorem same_face (e : E) : R.firstFace e = R.secondFace e ↔ G.Bridge e :=
  (R.sides_exist e).choose_spec.choose_spec.1

theorem sides (e : E) (U : R.Face) :
    e ∈ R.boundary U ↔ U = R.firstFace e ∨ U = R.secondFace e :=
  (R.sides_exist e).choose_spec.choose_spec.2 U

theorem first_mem (e : E) : e ∈ R.boundary (R.firstFace e) := (R.sides e _).mpr (.inl rfl)
theorem second_mem (e : E) : e ∈ R.boundary (R.secondFace e) := (R.sides e _).mpr (.inr rfl)

def faceAssignment : FaceAssignment E R.Face :=
  ⟨fun p => if p.2 then R.firstFace p.1 else R.secondFace p.1⟩

def incidence (U : R.Face) (e : E) :=
  (if R.firstFace e = U then 1 else 0) + (if R.secondFace e = U then 1 else 0)

theorem incidence_pos (U : R.Face) (e : E) : 0 < R.incidence U e ↔ e ∈ R.boundary U := by
  rw [R.sides,incidence]
  split_ifs <;> simp_all [eq_comm]

theorem incidence_two (U : R.Face) (e : E) :
    R.incidence U e = 2 ↔ e ∈ R.boundary U ∧ G.Bridge e := by
  rw [R.sides,← R.same_face,incidence]
  split_ifs <;> simp_all [eq_comm]

end
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Fintype E]

def faceDegree (U : R.Face) := R.faceAssignment.degree U

theorem degree_count (U : R.Face) : R.faceDegree U = ∑ e, R.incidence U e := by
  simp only [faceDegree,FaceAssignment.degree,Fintype.sum_prod_type,Fintype.sum_bool,
    faceAssignment,incidence,Bool.false_eq_true,if_true,if_false]

theorem face_degree_sum [Fintype R.Face] :
    (∑ U : R.Face, R.faceDegree U) = 2 * G.size :=
  R.faceAssignment.degree_sum

theorem face_handshake :
    letI := R.faces_finite
    letI := Fintype.ofFinite R.Face
    (∑ U : R.Face, R.faceDegree U) = 2 * G.size := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  exact R.face_degree_sum

theorem boundary_le (U : R.Face) : (R.boundary U).ncard ≤ R.faceDegree U := by
  classical
  rw [R.degree_count,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Fintype.card_subtype,Finset.card_filter]
  apply Finset.sum_le_sum
  intro e _
  split
  · next h => exact (R.incidence_pos _ _).mpr h
  exact Nat.zero_le _

end
end Xu.UGraph.Representation
