import XuGraph.Chapter06.PlaneSigns
import XuGraph.Chapter06.FaceColors
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Floor.Ring

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph

def signValue (s : E → ℝ) (a : E) : ℤ := if s a = 1 then 1 else -1

theorem sign_cast {s : E → ℝ} (u : ∀ i, s i = 1 ∨ s i = -1) (i : E) :
    (signValue s i : ℝ) = s i := by
  rcases u i with h|h <;> norm_num [signValue,h]

theorem sign_size (s : E → ℝ) (a : E) (r : ℤ) : |signValue s a * r| = |r| := by
  unfold signValue
  split <;> simp

theorem nz_residue {t : ℤ} (p : t ≠ 0) (b : |t| < k) : ¬ t ≡ 0 [ZMOD (k : ℤ)] := by
  intro h
  exact b.not_ge (Int.le_of_dvd (abs_pos.mpr p) ((dvd_abs _ _).mpr (Int.modEq_zero_iff_dvd.mp h)))

def tension (D : DGraph V E) (p : V → ℤ) (a : E) := p (D.tail a) - p (D.head a)

theorem integer_potential (h : D.CutVector fun e => (f e : ℝ)) :
    ∃ p, D.tension p = f := by
  obtain ⟨q,e⟩ := h
  refine ⟨fun x => ⌊q x⌋,funext fun i => ?_⟩
  have m : q (D.tail i) - q (D.head i) = (f i : ℝ) := congrFun e i
  have t : q (D.tail i) = q (D.head i) + (f i : ℝ) := by linarith
  simp only [tension,t,Int.floor_add_intCast,add_sub_cancel_left]

theorem residue_colors (b : 0 < k) (p : V → ℤ) (x : V) :
    ∃ c : V → Fin k, (c x).val = 0 ∧
      ∀ e, (c (D.tail e)).val - ((c (D.head e)).val : ℤ) ≡ D.tension p e [ZMOD (k : ℤ)] := by
  have m : (0 : ℤ) < k := by omega
  let c (v : V) : Fin k := ⟨((p v - p x) % k).toNat,by
    have := Int.emod_nonneg (p v - p x) m.ne'
    have := Int.emod_lt_of_pos (p v - p x) m
    omega⟩
  have t (v) : (c v).val ≡ p v - p x [ZMOD (k : ℤ)] := by
    change ((((p v - p x) % k).toNat : ℤ) % k) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ m.ne'),Int.emod_emod]
  exact ⟨c,by simp [c],fun e => by
    simpa only [sub_sub_sub_cancel_right,tension] using (t (D.tail e)).sub (t (D.head e))⟩

theorem proper_of_tension {p : V → ℤ} {c : V → Fin k}
    (u : ∀ i, D.tension p i ≠ 0) (l : ∀ i, |D.tension p i| < (k : ℤ))
    (h : ∀ e, (c (D.tail e)).val - ((c (D.head e)).val : ℤ) ≡ D.tension p e [ZMOD (k : ℤ)]) :
    D.underlying.Proper k c := by
  rintro x y ⟨a,e⟩ t
  have eq : c (D.tail a) = c (D.head a) := by
    change s(D.tail a,D.head a) = s(x,y) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t
    exact t.symm
  have z := (h a).symm
  rw [eq,sub_self] at z
  exact nz_residue (u a) (l a) z

end DGraph

end
end Xu
