import XuGraph.Chapter06.FaceSide
import XuGraph.Chapter06.EdgeTransfers

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}

open Finset
variable [Fintype V] [Fintype E]

omit [Fintype E] in
theorem order_busy (G : UGraph V E) : G.order ≤ G.busy.card + G.components := by
  let f : {x // x ∉ G.busy} → Quotient G.related := fun x => Quotient.mk G.related x.1
  have h : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ t
    have j : Relation.ReflTransGen G.Adj x y := Quotient.exact t
    apply Subtype.ext
    change x = y
    cases j with
    | refl => rfl
    | tail _ b => exact (v (mem_busy.mpr ⟨_,G.adj_symm b⟩)).elim
  have q : Nat.card {x // x ∉ G.busy} ≤ G.components := Nat.card_le_card_of_injective f h
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at q
  have r := card_filter_add_card_filter_not (s := univ) (fun x => x ∈ G.busy)
  rw [filter_mem_eq_inter,univ_inter,card_univ] at r
  unfold order
  omega

namespace Representation
variable (R : G.PlaneGraph)

theorem longSides_sum [Fintype R.Face] :
    ∑ e, R.longSides e = ∑ U : R.Face, if R.faceDegree U = 3 then 0 else R.faceDegree U := by
  have h (U : R.Face) : (if R.faceDegree U = 3 then 0 else R.faceDegree U) =
      ∑ e, if R.faceDegree U = 3 then 0 else R.incidence U e := by
    by_cases a : R.faceDegree U = 3
    · simp [a]
    simp only [if_neg a]
    exact R.degree_count U
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have eq (U : R.Face) :
      (if R.faceDegree U = 3 then 0 else R.incidence U e) =
      (if R.firstFace e = U then (if R.faceDegree (R.firstFace e) = 3 then 0 else 1) else 0) +
      (if R.secondFace e = U then (if R.faceDegree (R.secondFace e) = 3 then 0 else 1) else 0) := by
    unfold incidence
    split_ifs <;> grind
  simp_rw [eq]
  simp [sum_add_distrib,longSides]

theorem longSides_bound (h : 2 ≤ R.faceCount) (s : G.Simple) :
    12*R.faceCount + ∑ e, R.longSides e ≤ 8*G.size := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have t (U : R.Face) : 12 + (if R.faceDegree U = 3 then 0 else R.faceDegree U) ≤
      4*R.faceDegree U := by
    have d : 3 ≤ R.faceDegree U := ENat.coe_le_coe.mp ((girth_simple s).trans (R.girth_le_degree h U))
    split <;> omega
  have r := sum_le_sum (s := univ) fun U _ => t U
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,mul_comm _ 12,
    ← mul_sum,R.face_degree_sum,← R.longSides_sum] at r
  change 12*R.faceCount + _ ≤ _ at r
  omega

theorem longSides_budget (n : 2 ≤ G.busy.card) (s : G.Simple) :
    4*G.size + ∑ e, R.longSides e < 12*G.busy.card := by
  have a := G.order_busy
  have b := R.euler_components
  by_cases h : 2 ≤ R.faceCount
  · have := R.longSides_bound h s
    omega
  have t : ∑ e, R.longSides e ≤ ∑ _e : E, 2 :=
    sum_le_sum fun i _ => by unfold longSides;split_ifs <;> decide
  rw [sum_const,card_univ,smul_eq_mul] at t
  change _ ≤ G.size*2 at t
  omega

end Representation

end Xu.UGraph
