import XuGraph.Chapter01.PerronFrobenius
import XuGraph.Chapter01.SimplePrincipal

namespace Xu.DGraph
open Matrix Finset Spectrum
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E) {r : ℝ}

theorem largest_reverse (h : IsLargest D.adjMatrix r) : IsLargest D.reverse.adjMatrix r := by
  unfold IsLargest
  rw [reverse_spectrum]
  exact h

theorem largest_out (h : IsLargest D.adjMatrix r) : (D.minOut:ℝ) ≤ r ∧ r ≤ D.maxOut := by
  haveI := D.vertices
  obtain ⟨t,_,ht,_,_,maximal⟩ := largest_exists D.adjMatrix
  have e := largest_unique _ h ht
  have hi (x) : ∑ j, D.adjMatrix x j ≤ D.maxOut :=
    (D.adj_row x).le.trans (le_sup' _ (mem_univ _))
  have upper := norm_row_bound hi h.2.1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1] at upper
  refine ⟨?_,upper⟩
  rw [e]
  apply maximal _ (Perron.normalized _ (r := D.minOut) (x := fun _ => 1) (Nat.cast_nonneg _)
    (fun _ => zero_le_one) (sum_pos (fun _ _ => zero_lt_one) univ_nonempty) ?_)
  intro i
  simp only [mul_one,mulVec,dotProduct,map_apply,← Nat.cast_sum,D.adj_row]
  exact Nat.cast_le.mpr (inf'_le _ (mem_univ i))

theorem largest_bounds (h : IsLargest D.adjMatrix r) :
    ((D.minOut:ℝ) ≤ r ∧ r ≤ D.maxOut) ∧ ((D.minIn:ℝ) ≤ r ∧ r ≤ D.maxIn) :=
  ⟨D.largest_out h,D.reverse.largest_out (D.largest_reverse h)⟩

theorem regular_iff_equal (h : IsLargest D.adjMatrix r) :
    ((D.minOut:ℝ) = r ∧ r = D.maxOut ∧ (D.minIn:ℝ) = r ∧ r = D.maxIn) ↔
      ∃ d, D.Regular d := by
  haveI := D.vertices
  constructor
  · rintro ⟨a,b,c,d⟩
    have out : D.minOut = D.maxOut := Nat.cast_injective (a.trans b)
    have low : D.minOut = D.minIn := Nat.cast_injective (a.trans c.symm)
    have high : D.minIn = D.maxIn := Nat.cast_injective (c.trans d)
    refine ⟨D.minOut,fun x => ⟨le_antisymm ?_ (inf'_le _ (mem_univ x)),?_⟩⟩
    · rw [out];exact le_sup' _ (mem_univ x)
    rw [low]
    exact le_antisymm (high.symm ▸ (show D.inDegree x ≤ D.maxIn from le_sup' _ (mem_univ x)))
      (inf'_le _ (mem_univ x))
  rintro ⟨d,reg⟩
  have lo : D.minOut = d := inf'_eq_of_forall univ_nonempty _ fun x _ => (reg x).1
  have hi : D.maxOut = d := sup'_eq_of_forall univ_nonempty _ fun x _ => (reg x).1
  have li : D.minIn = d := inf'_eq_of_forall univ_nonempty _ fun x _ => (reg x).2
  have ui : D.maxIn = d := sup'_eq_of_forall univ_nonempty _ fun x _ => (reg x).2
  have b := D.largest_out h
  rw [lo,hi] at b
  simp [lo,hi,li,ui,le_antisymm b.2 b.1]

theorem minimum_out_equality (s : D.Strong) (h : IsLargest D.adjMatrix r)
    (eq : r = D.minOut) :
    (∀ x, (D.outDegree x:ℝ) = r) ∧ (Spectrum.spectrum D.adjMatrix).count (r:ℂ) = 1 := by
  haveI := D.vertices
  obtain ⟨t,f,ht,⟨nn,total⟩,eig,_⟩ := largest_exists D.adjMatrix
  have er := (largest_unique _ ht h).trans eq
  rw [er] at eig
  obtain ⟨a,_,mn⟩ := univ.exists_min_image f univ_nonempty
  have same (z) : f a = f z := by
    have reach := s a z
    induction reach with
    | refl => rfl
    | @tail x y _ arc ih =>
      have le (i) (m : i ∈ (univ : Finset V)) :
          (D.adjMatrix x i:ℝ) * f a ≤ D.adjMatrix x i * f i :=
        mul_le_mul_of_nonneg_left (mn i m) (Nat.cast_nonneg _)
      have ne : D.minOut ≤ D.outDegree x := inf'_le _ (mem_univ _)
      have e := (sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) (by
        rw [← sum_mul,← Nat.cast_sum,D.adj_row,eig,ih]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ne) (nn _))) y (mem_univ y)
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr ((D.adj_pos x y).mpr arc).ne') e
  obtain ⟨i,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  have reg (x) : D.outDegree x = D.minOut := by
    have val : ∑ j, (D.adjMatrix x j:ℝ)*f j = ∑ j, (D.adjMatrix x j:ℝ)*f i :=
      sum_congr rfl fun j _ => by rw [← same j,same i]
    rw [eig,← sum_mul,← Nat.cast_sum,D.adj_row,← same x,same i] at val
    exact Nat.cast_injective (mul_right_cancel₀ ne val.symm)
  rw [eq,Complex.ofReal_natCast]
  exact ⟨fun x => by rw [reg x],D.principal_multiplicity s reg⟩

theorem minimum_in_equality (s : D.Strong) (h : IsLargest D.adjMatrix r)
    (eq : r = D.minIn) :
    (∀ x, (D.inDegree x:ℝ) = r) ∧ (Spectrum.spectrum D.adjMatrix).count (r:ℂ) = 1 := by
  have val := D.reverse.minimum_out_equality (D.strong_reverse s) (D.largest_reverse h) eq
  rw [reverse_spectrum] at val
  exact val

end Xu.DGraph
