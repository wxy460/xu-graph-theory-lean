import XuGraph.Chapter06.ColorBlocks
import XuGraph.Chapter06.GreedyOrder
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Real.Sqrt

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} [Fintype V]

def classSize (c : V → Fin k) (i : Fin k) := #{x | c x = i}

theorem sum_classes (c : V → Fin k) : ∑ i, classSize c i = Fintype.card V := by
  simpa [classSize] using sum_fiberwise univ c (fun _ => (1 : ℕ))

theorem Independent.save {S : Set V} (a : G.Independent S) :
    G.Colorable (Sᶜ.ncard + 1) := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  let r := Fintype.equivFin (↥Sᶜ)
  refine ⟨fun x => if i : x ∈ Sᶜ then (r ⟨x,i⟩).castSucc else Fin.last _,?_⟩
  intro x y e
  by_cases i : x ∈ Sᶜ <;> by_cases j : y ∈ Sᶜ <;> simp only [dif_pos,dif_neg,i,j,not_false_eq_true]
  · exact fun h => a.1.ne e (congrArg Subtype.val (r.injective (Fin.castSucc_injective _ h)))
  · exact Fin.castSucc_ne_last _
  · exact (Fin.castSucc_ne_last _).symm
  exact (a.onSet x (not_not.mp i) y (not_not.mp j) e).elim

theorem HasChromaticNumber.independence_bounds (a : G.HasChromaticNumber k) :
    G.order ⌈/⌉ G.independenceNumber ≤ k ∧ k ≤ G.order+1-G.independenceNumber := by
  obtain ⟨S,m⟩ := independent_max (Colorable.loopless a.1)
  have t := a.2 m.1.save
  have u := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card,← m.number] at u
  refine ⟨?_,by unfold order; omega⟩
  apply (ceilDiv_le_iff_le_mul (show 0 < G.independenceNumber by rw [m.number]; exact (Set.ncard_pos (Set.toFinite S)).mpr m.1.2.1)).mpr
  obtain ⟨c,p⟩ := a.1
  have b (i : Fin k) : classSize c i ≤ G.independenceNumber := by
    have l := (a.classes p i).bound
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at l
    simpa [classSize,colorClass,Fintype.card_subtype] using l
  simpa [sum_classes,order,mul_comm] using sum_le_sum (s := univ) fun i _ => b i

theorem sum_class_squares (c : V → Fin k) :
    ∑ i, (classSize c i)^2 = ∑ x, classSize c (c x) := by
  rw [← sum_fiberwise univ c (fun x => classSize c (c x))]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _x ∈ univ.filter (fun x => c x = i), classSize c i := by
      rw [sum_const,smul_eq_mul,sq]; rfl
    _ = _ := sum_congr rfl fun x m => by rw [(mem_filter.mp m).2]

variable [Fintype E]

theorem HasChromaticNumber.edge_upper (a : G.HasChromaticNumber k) :
    k * (k-1) ≤ 2 * G.size := by
  by_cases b : 2 ≤ k
  · obtain ⟨H,h⟩ := a.critical b
    have t : (G.restrict H).size ≤ G.size := Fintype.card_subtype_le _
    exact (Nat.mul_le_mul h.value.order_le h.degree_bound).trans
      ((G.restrict H).average_bounds.1.trans (Nat.mul_le_mul_left 2 t))
  simp [show k-1=0 by omega]

theorem Proper.same_color_count [DecidableEq V] {c : V → Fin k} (p : G.Proper k c)
    (s : G.Simple) (x : V) : classSize c (c x) + G.degree x ≤ G.order := by
  rw [← G.lastSet_card s]
  have d : Disjoint (univ.filter fun y => c y = c x) (G.lastSet x) :=
    disjoint_left.mpr fun y i j => p x y ((G.lastSet_mem x y).mp j) (mem_filter.mp i).2.symm
  rw [classSize,← card_union_of_disjoint d]
  exact card_le_univ _

theorem HasChromaticNumber.edge_lower (a : G.HasChromaticNumber k) (s : G.Simple) :
    G.order^2 ≤ k * (G.order^2 - 2 * G.size) := by
  obtain ⟨c,p⟩ := a.1
  have d := sum_le_sum (s := univ) fun x _ => p.same_color_count s x
  rw [sum_add_distrib,← sum_class_squares,G.handshaking,sum_const,smul_eq_mul,card_univ] at d
  have t := sq_sum_le_card_mul_sum_sq (s := univ) (f := classSize c)
  rw [sum_classes,card_univ,Fintype.card_fin,Nat.cast_id] at t
  exact t.trans (Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le (by rw [sq];exact d)))

theorem HasChromaticNumber.edge_bounds (a : G.HasChromaticNumber k) (s : G.Simple) :
    (G.order : ℝ)^2 / ((G.order : ℝ)^2 - 2 * G.size) ≤ k ∧
    (k : ℝ) ≤ 1/2 + Real.sqrt (2 * G.size + 1/4) := by
  have u : (1 : ℝ) ≤ k := by exact_mod_cast a.pos
  have b := a.edge_lower s
  haveI := G.vertices
  have z : 0 < G.order^2 := pow_pos Fintype.card_pos _
  have d : 2 * G.size < G.order^2 := by
    by_contra! d
    rw [Nat.sub_eq_zero_of_le d,mul_zero] at b
    exact z.not_ge b
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr (show 2 * (G.size : ℝ) < (G.order : ℝ)^2 by exact_mod_cast d))).mpr
    have h := Nat.cast_le (α := ℝ) |>.mpr b
    rw [Nat.cast_mul,Nat.cast_sub d.le,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at h
    exact h
  have t : (k : ℝ) * (k-1) ≤ 2 * G.size := by
    have t := Nat.cast_le (α := ℝ) |>.mpr a.edge_upper
    rw [Nat.cast_mul,Nat.cast_sub a.pos,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at t
    exact t
  rw [add_comm,← sub_le_iff_le_add,Real.le_sqrt (by linarith) (by positivity)]
  nlinarith

end Xu.UGraph
