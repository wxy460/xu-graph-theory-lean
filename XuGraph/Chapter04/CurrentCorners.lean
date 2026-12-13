import XuGraph.Chapter04.SquaredRectangle

namespace Xu.Tiling
open Finset
noncomputable section
variable {E : Type*} {a b c d g s : ℝ}

theorem jump_flip (a b z : ℝ) : jump b a z = -jump a b z := by
  simp only [jump,neg_sub]

theorem sorted_jump (h : b - a = g) (k : 0 ≤ g) (x : ℝ) :
    jump (min a b) (min a b + |g|) x = jump a b x := by
  have e : a ≤ b := by linarith
  rw [min_eq_left e,abs_of_nonneg k,← h,add_sub_cancel]

theorem corner_product (e : s = 1 ∨ s = -1) (q : a - b = s * g)
    (p : d - c = g) (x y : ℝ) :
    jump a b x * (s * jump c d y) =
      -(jump (min a b) (min a b + |g|) x * jump (min c d) (min c d + |g|) y) := by
  have pos (a b u v k : ℝ) (l : 0 ≤ k) (i : a - b = s * k) (j : v - u = k) :
      jump a b x * (s * jump u v y) =
        -(jump (min a b) (min a b + |k|) x * jump (min u v) (min u v + |k|) y) := by
    rw [sorted_jump j l]
    rcases e with rfl|rfl
    · rw [one_mul] at i
      rw [min_comm a b,sorted_jump i l,jump_flip a b]
      ring
    · have t : b - a = k := by linarith
      rw [sorted_jump t l]
      ring
  rcases le_total 0 g with l|l
  · exact pos a b c d g l q p
  have h := pos b a d c (-g) (neg_nonneg.mpr l) (by rw [mul_neg,← q,neg_sub])
    (by rw [← p,neg_sub])
  rw [min_comm b a,min_comm d c,abs_neg,jump_flip a b,jump_flip c d,mul_neg,neg_mul_neg] at h
  exact h

theorem outer_product (e : s = 1 ∨ s = -1) (w : 0 < g) (q : a - b = s * -g)
    (m : min a b = 0) (x y : ℝ) :
    jump a b x * (s * jump 0 d y) = jump 0 g x * jump 0 d y := by
  rcases e with rfl|rfl
  · have f : a ≤ b := by linarith
    rw [min_eq_left f] at m
    rw [show b = g by linarith,m,one_mul]
  have f : b ≤ a := by linarith
  rw [min_eq_right f] at m
  rw [show a = g by linarith,m,jump_flip (0 : ℝ) g]
  ring

theorem Cover.positive {t : E → Tile} {S : Finset E} {w h}
    (c : Cover t S 0 w 0 h) (u : 0 < w) (v : 0 < h)
    (s : ∀ i ∈ S, 0 < (t i).side) : Tiles t S 0 w 0 h := by
  classical
  refine ⟨u,v,fun i m => ?_,c⟩
  have inside {x y} (k : (t i).Inside x y) : (0 ≤ x ∧ x < w) ∧ (0 ≤ y ∧ y < h) := by
    have f : 0 < band 0 w x * band 0 h y := by
      rw [← c]
      refine sum_pos' (fun j n => ?_) ⟨i,m,?_⟩
      · rw [Tile.footprint _ (s j n)]
        split <;> simp
      rw [Tile.footprint _ (s i m),if_pos k]
      exact one_pos
    rw [band_eq u.le,band_eq v.le] at f
    split_ifs at f <;> first | exact ⟨‹_›,‹_›⟩ | simp at f
  have p := (t i).inside_corner (s i m)
  obtain ⟨⟨a,b⟩,d,e⟩ := inside p
  exact ⟨s i m,a,le_of_not_gt fun l => (inside ⟨b.le,l,p.2.2⟩).1.2.false,d,
    le_of_not_gt fun l => (inside ⟨p.1,p.2.1,e.le,l⟩).2.2.false⟩

end
end Xu.Tiling
