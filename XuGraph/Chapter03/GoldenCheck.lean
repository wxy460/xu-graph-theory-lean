import XuGraph.Chapter03.SpatialModel
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Xu.Space.Golden
open Real

abbrev Number := ℤ × ℤ
abbrev Point := Number × Number × Number
def plus (x y : Number) : Number := (x.1+y.1,x.2+y.2)
def times (x y : Number) : Number := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)
def ip (x y : Point) :=
  plus (plus (times x.1 y.1) (times x.2.1 y.2.1)) (times x.2.2 y.2.2)

abbrev less (x y : Number) : Prop :=
  1000*x.1 + 1618*x.2 < 1000*y.1 + 1618*y.2 ∧ 1000*x.1 + 1619*x.2 < 1000*y.1 + 1619*y.2

noncomputable section
def read (x : Number) : ℝ := x.1 + x.2 * goldenRatio
def point (x : Point) : Vec := (read x.1,read x.2.1,read x.2.2)

theorem read_inj : Function.Injective read := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [read] at h
  by_cases m : b = d
  · subst d
    exact Prod.ext (Int.cast_injective (add_right_cancel h)) rfl
  exfalso
  apply goldenRatio_irrational.ne_rational (c-a) (b-d)
  rw [eq_div_iff (by exact_mod_cast sub_ne_zero.mpr m),Int.cast_sub,Int.cast_sub]
  linarith

theorem point_inj : Function.Injective point := by
  intro x y t
  simp only [point,Prod.mk.injEq,read_inj.eq_iff] at t
  exact Prod.ext t.1 (Prod.ext t.2.1 t.2.2)

theorem read_plus (x y : Number) : read (plus x y) = read x + read y := by simp [read,plus];ring

theorem read_times (x y : Number) : read (times x y) = read x * read y := by
  simp [read,times]
  linear_combination -(x.2:ℝ)*y.2 * goldenRatio_sq

theorem read_ip (x y : Point) : read (ip x y) = dot (point x) (point y) := by
  simp only [ip,read_plus,read_times,dot,point]

theorem accurate : 1618 < 1000 * goldenRatio ∧ 1000 * goldenRatio < 1619 := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have p := Real.sqrt_nonneg 5
  unfold goldenRatio
  constructor <;> nlinarith

theorem read_less {x y : Number} (m : less x y) : read x < read y := by
  have a : (1000:ℝ)*x.1 + 1618*x.2 < 1000*y.1 + 1618*y.2 := by exact_mod_cast m.1
  have b : (1000:ℝ)*x.1 + 1619*x.2 < 1000*y.1 + 1619*y.2 := by exact_mod_cast m.2
  unfold read
  rcases le_total (x.2:ℝ) y.2 with l|l
  · linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr accurate.1.le)]
  linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr accurate.2.le)]

def scale (r : Number) (x : Point) := (√(read r))⁻¹ • point x

theorem scale_inj {r : Number} (m : 0 < read r) : Function.Injective (scale r) := by
  intro x y t
  apply point_inj
  exact (smul_right_injective _ (inv_ne_zero ((Real.sqrt_pos.mpr m).ne'))) t

theorem scale_ip {r : Number} (m : 0 < read r) (x y : Point) :
    dot (scale r x) (scale r y) = read (ip x y) / read r := by
  rw [scale,scale,scaleL,scaleR,← mul_assoc,← mul_inv,← pow_two,Real.sq_sqrt m.le,read_ip,
    div_eq_mul_inv,mul_comm]

end
end Xu.Space.Golden
