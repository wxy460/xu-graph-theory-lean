import XuGraph.Chapter04.LevelSolutions

namespace Xu.Tiling
open Finset
namespace LevelSearch
variable {m n i : ℕ} {A : Finset Arc}

variable {keep : Bands → Bool} {t : List Arc} {z : List ℤ} {p : ℕ → ℝ}

theorem Harmonic.vertex (c : Plausible n A m) (h : Harmonic n A p)
    (p0 : p 0 = 0) (pn : p n = 0) (b : i ≤ n) : p i = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases l : i = 0
    · exact l ▸ p0
    by_cases u : i = n
    · exact u ▸ pn
    obtain ⟨e,s⟩ := card_pos.mp (c.internal i (by omega) (by omega)).1
    obtain ⟨k,q⟩ := mem_filter.mp s
    have j := (c.ordered e k).1
    have w := h.energy c (p0.trans pn.symm) e k
    rw [gap,q,ih e.1 (by omega) (by omega),sub_zero] at w
    exact w

theorem balance_real (z : List ℤ) (i : ℕ) (e : Arc) :
    term (fun j => ↑(height z j)) i e = (balance z i e : ℝ) := by
  simp [term,balance,difference,gap]

theorem pattern (k : verified keep n t z) (nd : t.Nodup)
    (c : Plausible n t.toFinset m) (h : Harmonic n t.toFinset p)
    (d : Set.InjOn (gap p) ↑t.toFinset) (s : ∀ j < n, p j < p (j+1))
    (p0 : p 0 = 0) (pn : 0 < p n) :
    keep (bands n t z) ∧ ∃ a : ℝ, 0 < a ∧ ∀ j ≤ n, p j = a * height z j := by
  simp only [verified,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range,Bool.or_eq_true] at k
  obtain ⟨⟨⟨h0,hn⟩,b⟩,u⟩ := k
  let q (i) : ℝ := height z i
  have bq : Harmonic n t.toFinset q := by
    intro i r f
    have g := (b i f).resolve_left (by omega)
    rw [← List.sum_toFinset _ nd] at g
    have v := congrArg (Int.cast (R := ℝ)) g
    rw [Int.cast_sum,Int.cast_zero] at v
    simpa only [q,balance_real] using v
  have v : 0 < q n := by unfold q; exact_mod_cast hn
  let a := p n / q n
  have e : 0 < a := div_pos pn v
  have eq (i) (r : i ≤ n) : p i = a * q i := by
    have st : p 0 - a * q 0 = 0 := by simp [p0,q,h0]
    have fin : p n - a * q n = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ v.ne').symm
    exact sub_eq_zero.mp ((h.affine bq a).vertex c st fin r)
  have inc : increasing n z := by
    rw [increasing,List.all_eq_true]
    intro i j
    have m := List.mem_range.mp j
    have w := s i m
    rw [eq i m.le,eq _ m] at w
    rw [decide_eq_true_eq]
    have j := lt_of_mul_lt_mul_left w e.le
    unfold q at j
    exact_mod_cast j
  refine ⟨?_,a,e,eq⟩
  rcases u with (l|l)|l
  · simp [inc] at l
  · simp only [repeatGap,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at l
    obtain ⟨f,u,g,v,i,j⟩ := l
    have hl (e) (r : e ∈ t) : gap p e = a * (difference z e : ℝ) := by
      obtain ⟨s,b⟩ := c.ordered e (List.mem_toFinset.mpr r)
      rw [gap,eq _ b,eq _ (s.le.trans b)]
      simp only [difference,Int.cast_sub,mul_sub,q]
    exact (i (d (List.mem_toFinset.mpr u) (List.mem_toFinset.mpr v)
      (by rw [hl _ u,hl _ v,j]))).elim
  exact l

end LevelSearch

end Xu.Tiling
