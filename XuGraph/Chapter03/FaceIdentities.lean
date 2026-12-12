import XuGraph.Chapter03.PlanarBounds
import XuGraph.Chapter02.TreeDegrees

namespace Xu
open Finset
open scoped Classical
noncomputable section

theorem sum_by_class {A : Type*} [Fintype A] (d : A → ℕ) (w : ℕ → ℤ)
    {m : ℕ} (h : ∀ x, d x ≤ m) :
    (∑ k ∈ range (m+1), w k * (#{x | d x = k} : ℤ)) = ∑ x, w (d x) := by
  calc
    _ = ∑ k ∈ range (m+1), ∑ x, if d x = k then w k else 0 := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by simp [Nat.lt_succ_of_le (h x)]

namespace UGraph
variable {V E : Type*} {G : UGraph V E}

def MaximalPlanar (G : UGraph V E) := G.Simple ∧ G.Planar ∧
  ∀ x y, x ≠ y → ¬G.Adj x y → (G.addEdge x y).Nonplanar

def Triangulation (_R : G.PlaneGraph) := G.MaximalPlanar

theorem add_simple (s : G.Simple) {x y : V} (ne : x ≠ y) (n : ¬G.Adj x y) :
    (G.addEdge x y).Simple := by
  constructor
  · rintro (_|e)
    · exact ne
    exact s.1 e
  rintro (_|e) (_|f) h
  · rfl
  · exact (n ⟨f,h.symm⟩).elim
  · exact (n ⟨e,h⟩).elim
  exact congrArg some (s.2 h)

variable [Fintype V] [Fintype E]

theorem maximal_of_size (s : G.Simple) (p : G.Planar) (n : 3 ≤ G.order)
    (h : G.size + 6 = 3 * G.order) : G.MaximalPlanar := by
  refine ⟨s,p,fun x y ne a q => ?_⟩
  have b := q.edges (add_simple s ne a) n
  change Fintype.card (Option E) + 6 ≤ 3 * G.order at b
  rw [Fintype.card_option] at b
  unfold size at h
  omega

namespace Representation
variable (R : G.PlaneGraph)

def faceClass [Fintype R.Face] (i : ℕ) : Finset R.Face := univ.filter (fun U => R.faceDegree U = i)

theorem degree_le_size (U : R.Face) : R.faceDegree U ≤ 2 * G.size := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  rw [← R.face_degree_sum]
  exact single_le_sum (f := R.faceDegree) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem all_degrees {k : ℕ} (h : ∀ U, R.faceDegree U = k) : k * R.faceCount = 2 * G.size := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  rw [← R.face_degree_sum,faceCount,Nat.card_eq_fintype_card]
  simp [h,mul_comm]

theorem all_three_iff (s : G.Simple) (n : 3 ≤ G.order) :
    (G.Connected ∧ ∀ U, R.faceDegree U = 3) ↔ G.size + 6 = 3 * G.order := by
  constructor
  · rintro ⟨c,f⟩
    have a := R.all_degrees f
    have b := R.euler c
    omega
  intro eq
  have a := R.euler_components
  have b := G.components_pos
  have h : 2 ≤ R.faceCount := by omega
  have lo (U : R.Face) : 3 ≤ R.faceDegree U :=
    ENat.coe_le_coe.mp (le_trans (girth_simple s) (R.girth_le_degree h U))
  have t := R.face_lower_sum lo
  refine ⟨G.connected_iff_one.mpr (by omega),fun U => le_antisymm ?_ (lo U)⟩
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  by_contra! lt
  have r := sum_lt_sum (s := univ) (fun W _ => lo W) ⟨U,mem_univ U,lt⟩
  rw [R.face_degree_sum,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at r
  unfold faceCount at t a
  omega

include R in
theorem four_faces (c : G.Connected) (f : ∀ U, R.faceDegree U = 4) :
    G.size + 4 = 2 * G.order := by
  have a := R.all_degrees f
  have b := R.euler c
  omega

variable [DecidableEq V]

theorem cubic_balance [Fintype R.Face] (c : G.Connected) (r : G.Cubic) :
    (∑ k ∈ range (2 * G.size + 1), (6 - (k : ℤ)) * ((R.faceClass k).card : ℤ)) = 12 := by
  have a := G.regular_count r
  have b := R.euler c
  unfold faceClass
  rw [sum_by_class R.faceDegree (fun i => 6 - (i : ℤ)) R.degree_le_size,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,R.face_degree_sum,
    ← Nat.card_eq_fintype_card]
  unfold faceCount at b
  omega

theorem cubic_small_face (c : G.Connected) (r : G.Cubic) :
    ∃ U, R.faceDegree U < 6 := by
  by_contra! h
  have a := G.regular_count r
  have b := R.euler c
  have d := R.face_lower_sum h
  omega

end Representation
end UGraph
end
end Xu
