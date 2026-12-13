import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Xu.Tiling
noncomputable section
open Finset

def band (l r x : ℝ) : ℝ := (if l ≤ x then 1 else 0) - (if r ≤ x then 1 else 0)

def jump (l r z : ℝ) : ℝ := (if l = z then 1 else 0) - (if r = z then 1 else 0)

theorem band_eq {l r : ℝ} (h : l ≤ r) (x : ℝ) :
    band l r x = if l ≤ x ∧ x < r then 1 else 0 := by
  by_cases a : l ≤ x
  · by_cases b : r ≤ x
    · simp [band,a,b,not_lt.mpr b]
    simp [band,a,b,lt_of_not_ge b]
  simp [band,a,not_le.mpr ((lt_of_not_ge a).trans_le h)]

theorem band_in {l r x : ℝ} (a : l ≤ x) (b : x < r) : band l r x = 1 := by
  simp [band,a,not_le.mpr b]

theorem band_zero {l r x : ℝ} (h : l ≤ r) (a : x < l ∨ r ≤ x) : band l r x = 0 := by
  rw [band_eq h,if_neg]
  rintro ⟨p,q⟩
  exact a.elim (not_lt.mpr p) (not_le.mpr q)

theorem immediately_before (U : Finset ℝ) (z : ℝ) :
    ∃ y < z, ∀ u ∈ U, u ≤ y ↔ u < z := by
  let A := insert (z-1) (U.filter (· < z))
  have m : A.Nonempty := ⟨_,mem_insert_self _ _⟩
  have a : A.max' m < z := by
    rcases mem_insert.mp (max'_mem A m) with e|b
    · linarith
    exact (mem_filter.mp b).2
  exact ⟨_,a,fun u i => ⟨fun p => p.trans_lt a,fun t => le_max' _ _
    (mem_insert_of_mem (mem_filter.mpr ⟨i,t⟩))⟩⟩

theorem immediately_after (U : Finset ℝ) (z : ℝ) :
    ∃ y > z, ∀ u ∈ U, u < y ↔ u ≤ z := by
  let A := insert (z+1) (U.filter (z < ·))
  have m : A.Nonempty := ⟨_,mem_insert_self _ _⟩
  have a : z < A.min' m := by
    rcases mem_insert.mp (min'_mem A m) with e|b
    · linarith
    exact (mem_filter.mp b).2
  refine ⟨_,a,fun u i => ⟨fun p => ?_,fun t => t.trans_lt a⟩⟩
  by_contra! h
  exact p.not_ge (min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨i,h⟩)))

variable {E : Type*} {S : Finset E} {l r w : E → ℝ} {a b c : ℝ}

def stops (S : Finset E) (l r : E → ℝ) (a b : ℝ) :=
  insert a (insert b (S.image l ∪ S.image r))

theorem jump_of_bands
    (h : ∀ x, ∑ i ∈ S, w i * band (l i) (r i) x = c * band a b x) (z : ℝ) :
    ∑ i ∈ S, w i * jump (l i) (r i) z = c * jump a b z := by
  let U := stops S l r a b
  obtain ⟨y,_,t⟩ := immediately_before U z
  have j (u : ℝ) (m : u ∈ U) :
      (if u ≤ z then (1 : ℝ) else 0) - (if u ≤ y then 1 else 0) =
      if u = z then 1 else 0 := by
    simp only [t u m]
    rcases lt_trichotomy u z with f|f|f
    · simp [f,f.le,f.ne]
    · simp [f]
    simp [not_le.mpr f,not_lt.mpr f.le,f.ne']
  have d (u v : ℝ) (m : u ∈ U) (n : v ∈ U) :
      jump u v z = band u v z - band u v y := by
    rw [jump,← j u m,← j v n,band,band]
    ring
  rw [d a b (by simp [U,stops]) (by simp [U,stops]),mul_sub,← h,← h,← sum_sub_distrib]
  refine sum_congr rfl fun i m => ?_
  rw [d _ _ (by simp [U,stops,mem_image_of_mem l m]) (by simp [U,stops,mem_image_of_mem r m]),
    mul_sub]

theorem sum_jumps (f : ℝ → ℝ) {U : Finset ℝ} (u v : ℝ) (hu : u ∈ U) (hv : v ∈ U) :
    ∑ z ∈ U, f z * jump u v z = f u - f v := by
  simp [jump,mul_sub,sum_sub_distrib,hu,hv]

theorem apply_jumps
    (h : ∀ z, ∑ i ∈ S, w i * jump (l i) (r i) z = c * jump a b z) (f : ℝ → ℝ) :
    ∑ i ∈ S, w i * (f (l i) - f (r i)) = c * (f a - f b) := by
  let U := stops S l r a b
  calc
    _ = ∑ i ∈ S, ∑ z ∈ U, f z * (w i * jump (l i) (r i) z) := by
      refine sum_congr rfl fun i m => ?_
      rw [← sum_jumps f (U := U) (l i) (r i) (by simp [U,stops,mem_image_of_mem l m])
        (by simp [U,stops,mem_image_of_mem r m]),mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_comm,← sum_jumps f (U := U) a b (by simp [U,stops]) (by simp [U,stops]),mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum,h,mul_left_comm]

theorem bands_of_jumps
    (h : ∀ z, ∑ i ∈ S, w i * jump (l i) (r i) z = c * jump a b z) (x : ℝ) :
    ∑ i ∈ S, w i * band (l i) (r i) x = c * band a b x :=
  apply_jumps h (fun u => if u ≤ x then 1 else 0)

theorem integrate_bands
    (h : ∀ x, ∑ i ∈ S, w i * band (l i) (r i) x = c * band a b x) (f : ℝ → ℝ) :
    ∑ i ∈ S, w i * (f (r i) - f (l i)) = c * (f b - f a) := by
  simpa only [neg_sub_neg] using apply_jumps (jump_of_bands h) (fun x => -f x)

end
end Xu.Tiling
