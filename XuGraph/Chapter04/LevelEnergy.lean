import XuGraph.Chapter04.LevelSearch
import XuGraph.Chapter04.SquaredRectangle
import Mathlib.Tactic.FieldSimp

namespace Xu.Tiling.LevelSearch
open Finset
noncomputable section
variable {n limit : ℕ} {A : Finset Arc} {p q : ℕ → ℝ}

def gap (p : ℕ → ℝ) (e : Arc) := p e.2 - p e.1

def term (p : ℕ → ℝ) (i : ℕ) (e : Arc) :=
  (if e.1 = i then gap p e else 0) - (if e.2 = i then gap p e else 0)

def Harmonic (n : ℕ) (A : Finset Arc) (p : ℕ → ℝ) :=
  ∀ i, 0 < i → i < n → ∑ e ∈ A, term p i e = 0

theorem Harmonic.energy (h : Harmonic n A p) (c : Plausible n A limit) (b : p 0 = p n)
    (e : Arc) (m : e ∈ A) : gap p e = 0 := by
  have z : ∑ i ∈ range (n+1), ∑ a ∈ A, (p 0 - p i) * term p i a = 0 := by
    refine sum_eq_zero fun i k => ?_
    rw [← mul_sum]
    have f := mem_range.mp k
    by_cases u : i = 0
    · simp [u]
    by_cases v : i = n
    · rw [v,b,sub_self,zero_mul]
    rw [h i (by omega) (by omega),mul_zero]
  rw [sum_comm] at z
  have energy : ∑ a ∈ A, gap p a ^ 2 = 0 := by
    rw [← z]
    apply sum_congr rfl
    intro a t
    have r := c.ordered a t
    have f : a.1 ∈ range (n+1) := mem_range.mpr (by omega)
    have g : a.2 ∈ range (n+1) := mem_range.mpr (by omega)
    simp only [term,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq,f,g,if_true,gap]
    ring
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp energy e m)

theorem Harmonic.affine (h : Harmonic n A p) (k : Harmonic n A q) (r : ℝ) :
    Harmonic n A (fun i => p i - r * q i) := by
  intro i a b
  have pair (e : Arc) :
      term (fun i => p i - r * q i) i e = term p i e - r * term q i e := by
    unfold term gap
    split_ifs <;> ring
  simp only [pair,sum_sub_distrib,← mul_sum,h i a b,k i a b,mul_zero,sub_zero]

theorem Harmonic.transfer (h : Harmonic n A p) (k : Harmonic n A q) (c : Plausible n A limit)
    (d : q n ≠ q 0) {e f : Arc} (m : e ∈ A) (l : f ∈ A) (t : gap q e = gap q f) :
    gap p e = gap p f := by
  let r := (p n - p 0) / (q n - q 0)
  have s : p 0 - r * q 0 = p n - r * q n := by
    have z : r * (q n - q 0) = p n - p 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr d)
    linarith
  have w (i) (a : i ∈ A) : gap p i = r * gap q i := by
    have b := (h.affine k r).energy c s i a
    unfold gap at *
    linarith
  rw [w _ m,w _ l,t]

end
end Xu.Tiling.LevelSearch
