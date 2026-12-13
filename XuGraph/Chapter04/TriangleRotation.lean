import XuGraph.Chapter04.SliceAlign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace Xu.Dissection
open Set
noncomputable section

abbrev Plane := ℝ × ℝ

def form (a b : ℝ) : Plane →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

@[simp] theorem form_apply (a b : ℝ) (p : Plane) : form a b p = a*p.1 + b*p.2 := rfl

def lengthSq (p : Plane) := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

structure Equilateral where
  a : ℝ
  b : ℝ
  unit : a^2 - a*b + b^2 = 1
  u : ℝ
  v : ℝ
  w : ℝ

namespace Equilateral
variable (T : Equilateral)

def side := T.u + T.v + T.w
def X := form T.a T.b
def Y := form (-T.b) (T.a-T.b)
def Z := form (T.b-T.a) (-T.a)

def walls : Body Plane (Option Bool)
  | none => ⟨T.X,T.u⟩
  | some false => ⟨T.Y,T.v⟩
  | some true => ⟨T.Z,T.w⟩

def unrotate (x y : ℝ) : Plane := ((T.a-T.b)*x-T.b*y,T.b*x+T.a*y)

theorem rotate_length (p : Plane) : lengthSq (T.X p,T.Y p) = lengthSq p := by
  simp only [lengthSq,X,Y,form_apply]
  linear_combination (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) * T.unit

theorem undo (x y : ℝ) : T.X (T.unrotate x y) = x ∧ T.Y (T.unrotate x y) = y ∧
    T.Z (T.unrotate x y) = -x-y := by
  simp only [X,Y,Z,unrotate,form_apply]
  refine ⟨?_,?_,?_⟩
  · linear_combination x * T.unit
  · linear_combination y * T.unit
  · linear_combination (-x-y) * T.unit

theorem covered {p : Plane} : p ∈ ClosedRegion T.walls ↔
    T.X p ≤ T.u ∧ T.Y p ≤ T.v ∧ T.Z p ≤ T.w := by
  exact ⟨fun h => ⟨h none,h (some false),h (some true)⟩,fun h i => by
    rcases i with _|(_|_)
    · exact h.1
    · exact h.2.1
    · exact h.2.2⟩

theorem inside {p : Plane} : p ∈ Core T.walls ↔
    T.X p < T.u ∧ T.Y p < T.v ∧ T.Z p < T.w := by
  exact ⟨fun h => ⟨h none,h (some false),h (some true)⟩,fun h i => by
    rcases i with _|(_|_)
    · exact h.1
    · exact h.2.1
    · exact h.2.2⟩

theorem solid (l : 0 < T.side) : (Core T.walls).Nonempty := by
  refine ⟨T.unrotate (T.u-T.side/3) (T.v-T.side/3),T.inside.mpr ?_⟩
  obtain ⟨x,y,z⟩ := T.undo (T.u-T.side/3) (T.v-T.side/3)
  rw [x,y,z]
  unfold side at *
  exact ⟨by linarith,by linarith,by linarith⟩

theorem nz (i) : (T.walls i).n ≠ 0 := by
  intro h
  have k : (T.walls i).n (T.unrotate 1 1) = 0 := by rw [h];rfl
  obtain ⟨a,b,c⟩ := T.undo 1 1
  rcases i with _|(_|_) <;> simp only [walls] at k <;> linarith

def Parallel := T.a = 0 ∨ T.b = 0 ∨ T.a = T.b

theorem test (i) (h : (T.walls i).n (1,0) ≠ 0) : T.Parallel ↔
    (T.walls i).n (0,1) = 0 ∨ (T.walls i).n (0,1) = (T.walls i).n (1,0) := by
  unfold Parallel
  rcases i with _|(_|_) <;> simp [walls,X,Y,Z] at h ⊢ <;> grind

def standard (l : ℝ) : Equilateral := ⟨-1,0,by norm_num,0,0,l⟩

theorem standard_hit (l : ℝ) (p : Plane) :
    p ∈ ClosedRegion (standard l).walls ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ l := by
  simp [covered,standard,X,Y,Z]

variable {E : Type*} [Finite E] {D : E → Equilateral} {l : ℝ}

theorem parallel (h : Partition (standard l).walls (fun i => (D i).walls)) :
    ∀ i, (D i).Parallel := by
  refine h.alignment _ (1,0) ?_ ⟨(standard l).nz,fun i => (D i).nz⟩ ?_
  · intro p
    refine ⟨l-p.1,fun t m => ?_⟩
    obtain ⟨_,b,c⟩ := (standard_hit _ _).mp m
    simp at b c
    linarith
  intro i n C a r s u v t
  apply n
  apply ((D i).test r u).mpr
  have k : (C s).n (0,1) = 0 ∨ (C s).n (0,1) = (C s).n (1,0) := by
    rcases a with rfl|⟨j,p,rfl⟩
    · exact ((standard l).test s v).mp (.inr (.inl rfl))
    exact ((D j).test s v).mp p
  specialize t (0,1)
  rcases k with k|k
  · rw [k,mul_zero] at t
    exact .inl ((mul_eq_zero.mp t.symm).resolve_left v)
  rw [k,mul_comm] at t
  exact .inr (mul_left_cancel₀ v t.symm)

end Equilateral
end
end Xu.Dissection
