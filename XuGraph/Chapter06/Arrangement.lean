import XuGraph.Chapter03.Regions

namespace Xu.Arrangement
open Set
open scoped Classical
noncomputable section

inductive Line
  | vertical (x : ℝ)
  | graph (slope offset : ℝ)

namespace Line

def height : Line → ℂ → ℝ
  | .vertical x,z => z.re - x
  | .graph m b,z => z.im - (m * z.re + b)

theorem coordinates (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ L : Line, ∀ z : ℂ, L.height z = 0 ↔ a * z.re + b * z.im = c := by
  by_cases t : b = 0
  · have s := h.resolve_right (not_ne_iff.mpr t)
    refine ⟨.vertical (c/a), fun z => ?_⟩
    simp [height,t,sub_eq_zero,eq_div_iff s,mul_comm]
  refine ⟨.graph (-a/b) (c/b),fun z => ?_⟩
  rw [height,sub_eq_zero,div_mul_eq_mul_div,← add_div,eq_div_iff t]
  constructor <;> intro e <;> linarith

theorem unique {x y : ℂ} (n : x ≠ y) {L M : Line} (a : L.height x = 0)
    (b : L.height y = 0) (c : M.height x = 0) (d : M.height y = 0) : L = M := by
  cases L <;> cases M <;> simp only [height,sub_eq_zero] at *
  · rw [← a,← c]
  · exact (n (Complex.ext (a.trans b.symm) (by rw [c,d,a,b]))).elim
  · exact (n (Complex.ext (c.trans d.symm) (by rw [a,b,c,d]))).elim
  rename_i m u r v
  have z : x.re ≠ y.re := fun k => n (Complex.ext k (by rw [a,b,k]))
  have p : (m-r) * (x.re-y.re) = 0 := by linarith
  have q := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr z))
  subst r
  rw [show u = v by linarith]

theorem cont (L : Line) : Continuous L.height := by
  cases L <;> unfold height <;> fun_prop

theorem affine (L : Line) (x y : ℂ) (a b : ℝ) (h : a + b = 1) :
    L.height (a • x + b • y) = a * L.height x + b * L.height y := by
  have t : b = 1 - a := by linarith
  cases L <;> simp [height,t] <;> ring

end Line

variable {A : Finset Line}
def lines (A : Finset Line) : Set ℂ := {z | ∃ L ∈ A, L.height z = 0}
abbrev Cell (A : Finset Line) := Region (lines A)

def positive (U : Cell A) := A.filter fun L => 0 < L.height U.anchor
def paint (U : Cell A) : Fin 2 := ⟨(positive U).card % 2, Nat.mod_lt _ (by decide)⟩

variable {U W : Cell A} {x y : ℂ} {L : Line}

theorem sign (a : L ∈ A) (m : x ∈ U.points) (n : y ∈ U.points)
    (h : 0 < L.height x) : 0 < L.height y := by
  by_contra! t
  obtain ⟨z,p,q⟩ := U.connected.isPreconnected.intermediate_value n m L.cont.continuousOn
    (show (0 : ℝ) ∈ Icc (L.height y) (L.height x) from ⟨t,h.le⟩)
  exact U.outside p ⟨L,a,q⟩

theorem sign_mem (a : L ∈ A) (m : x ∈ U.points) : L ∈ positive U ↔ 0 < L.height x := by
  rw [positive,Finset.mem_filter,and_iff_right a]
  exact ⟨sign a U.anchor_mem m,sign a m U.anchor_mem⟩

theorem one_cell (m : x ∈ U.points) (n : y ∈ W.points) (t : positive U = positive W) : U = W := by
  have line : segment ℝ x y ⊆ (lines A)ᶜ := by
    rintro _ ⟨a,b,s,r,p,rfl⟩ ⟨L,h,e⟩
    have good : 0 < L.height x ↔ 0 < L.height y := by rw [← sign_mem h m,← sign_mem h n,t]
    have z : L.height x ≠ 0 := fun q => U.outside m ⟨_,h,q⟩
    have w : L.height y ≠ 0 := fun q => W.outside n ⟨_,h,q⟩
    rw [L.affine _ _ _ _ p] at e
    rcases lt_or_eq_of_le s with a0|a0
    · rcases lt_or_gt_of_ne z with b0|b0
      · have b1 := lt_of_le_of_ne (not_lt.mp (mt good.mpr b0.not_gt)) w
        linarith [mul_neg_of_pos_of_neg a0 b0,mul_nonpos_of_nonneg_of_nonpos r b1.le]
      linarith [mul_pos a0 b0,mul_nonneg r (good.mp b0).le]
    rw [← a0,show b = 1 by linarith] at e
    exact w (by simpa using e)
  exact U.eq_of_mem W (U.maximal (convex_segment x y).isPreconnected line (left_mem_segment ℝ x y)
    m (right_mem_segment ℝ x y)) n

theorem on_line (m : L ∈ positive U) (n : L ∉ positive W)
    (xU : x ∈ closure U.points) (xW : x ∈ closure W.points) : L.height x = 0 := by
  have h := (Finset.mem_filter.mp m).1
  have l : U.points ⊆ {p | 0 ≤ L.height p} :=
    fun _ a => ((sign_mem h a).mp m).le
  have r : W.points ⊆ {p | L.height p ≤ 0} :=
    fun _ a => not_lt.mp (mt (sign_mem h a).mpr n)
  exact le_antisymm (closure_minimal r (isClosed_le L.cont continuous_const) xW)
    (closure_minimal l (isClosed_le continuous_const L.cont) xU)

def Neighbors (U W : Cell A) :=
  U ≠ W ∧ ∃ x y, x ≠ y ∧ x ∈ closure U.points ∩ closure W.points ∧
    y ∈ closure U.points ∩ closure W.points

theorem Neighbors.symm (a : Neighbors U W) : Neighbors W U := by
  obtain ⟨n,x,y,t,h,j⟩ := a
  exact ⟨n.symm,x,y,t,⟨h.2,h.1⟩,j.2,j.1⟩

theorem Neighbors.erase (a : Neighbors U W) (m : L ∈ positive U) (n : L ∉ positive W) :
    (positive U).erase L = positive W := by
  obtain ⟨_,x,y,q,h,j⟩ := a
  ext M
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨t,r⟩
    by_contra e
    exact t (Line.unique q (on_line r e h.1 h.2) (on_line r e j.1 j.2)
      (on_line m n h.1 h.2) (on_line m n j.1 j.2))
  intro w
  refine ⟨fun d => n (d ▸ w),?_⟩
  by_contra e
  exact n (Line.unique q (on_line w e h.2 h.1) (on_line w e j.2 j.1)
    (on_line m n h.1 h.2) (on_line m n j.1 j.2) ▸ w)

theorem two (a : Neighbors U W) : paint U ≠ paint W := by
  have h : positive U ≠ positive W := fun d => a.1 (one_cell U.anchor_mem W.anchor_mem d)
  obtain ⟨L,w⟩ := not_forall.mp (mt Finset.ext h)
  intro e
  have v : (positive U).card % 2 = (positive W).card % 2 := congrArg Fin.val e
  by_cases m : L ∈ positive U
  · have s := Finset.card_erase_add_one m
    rw [a.erase m (fun q => w (iff_of_true m q))] at s
    omega
  have d : L ∈ positive W := by_contra fun n => w (iff_of_false m n)
  have s := Finset.card_erase_add_one d
  rw [a.symm.erase d m] at s
  omega

theorem finite (A : Finset Line) : Finite (Cell A) := by
  let f (U : Cell A) : ↥A.powerset :=
    ⟨positive U,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  exact Finite.of_injective f (fun U W e =>
    one_cell U.anchor_mem W.anchor_mem (congrArg Subtype.val e))

theorem arrangement (A : Finset Line) : ∃ c : Cell A → Fin 2, ∀ U W, Neighbors U W → c U ≠ c W :=
  ⟨paint,fun _ _ => two⟩

end
end Xu.Arrangement
