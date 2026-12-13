import XuGraph.Chapter04.SliceAlign
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators

namespace Xu.Dissection
open Set
noncomputable section
abbrev Space := Fin 3 → ℝ

structure Cube where
  dir : Fin 3 → Space
  orth : ∀ i j, ∑ k, dir i k * dir j k = if i = j then 1 else 0
  lo : Space
  side : ℝ

namespace Cube

def basis (i : Fin 3) : Space := fun k => if k = i then 1 else 0
def standard (w : ℝ) : Cube := ⟨basis,by intro i j; simp [basis,eq_comm],0,w⟩
variable (C : Cube)

def axis (i : Fin 3) : Space →ₗ[ℝ] ℝ :=
  ∑ j : Fin 3, C.dir i j • (LinearMap.proj j : Space →ₗ[ℝ] ℝ)

theorem axis_apply (i) (p : Space) : C.axis i p = ∑ k, C.dir i k * p k := by
  simp [axis,LinearMap.sum_apply]

theorem axis_dir (i j) : C.axis i (C.dir j) = if i = j then 1 else 0 :=
  (C.axis_apply _ _).trans (C.orth i j)

theorem axis_basis (i k) : C.axis i (basis k) = C.dir i k := by
  simp [axis_apply,basis,mul_ite]

theorem standard_axis (w) (i) (p : Space) : (standard w).axis i p = p i := by
  simp [axis_apply,standard,basis,ite_mul]

def walls : Body Space (Fin 3 × Bool)
  | (i,false) => ⟨-C.axis i,-C.lo i⟩
  | (i,true) => ⟨C.axis i,C.lo i + C.side⟩

theorem closed_iff {p : Space} : p ∈ ClosedRegion C.walls ↔
    ∀ i, C.lo i ≤ C.axis i p ∧ C.axis i p ≤ C.lo i+C.side := by
  refine ⟨fun h i => ⟨neg_le_neg_iff.mp (h (i,false)),h (i,true)⟩,?_⟩
  rintro h ⟨i,_|_⟩
  · exact neg_le_neg (h i).1
  exact (h i).2

theorem core_iff {p : Space} : p ∈ Core C.walls ↔
    ∀ i, C.lo i < C.axis i p ∧ C.axis i p < C.lo i+C.side := by
  refine ⟨fun h i => ⟨neg_lt_neg_iff.mp (h (i,false)),h (i,true)⟩,?_⟩
  rintro h ⟨i,_|_⟩
  · exact neg_lt_neg (h i).1
  exact (h i).2

theorem standard_hit (w) (p : Space) :
    p ∈ ClosedRegion (standard w).walls ↔ ∀ k, 0 ≤ p k ∧ p k ≤ w := by
  rw [closed_iff]
  simp only [standard_axis]
  simp [standard]

theorem nonzero (i) : (C.walls i).n ≠ 0 := by
  rintro m
  obtain ⟨i,_|_⟩ := i <;>
    have k := congrArg (fun f : Space →ₗ[ℝ] ℝ => f (C.dir i)) m <;>
    simp [walls,axis_dir] at k

theorem solid (s : 0 < C.side) : (Core C.walls).Nonempty := by
  refine ⟨∑ j, (C.lo j+C.side/2) • C.dir j,C.core_iff.mpr fun i => ?_⟩
  simp [map_sum,map_smul,axis_dir,mul_ite]
  exact s

def Facing (k : Fin 3) := ∃ i, ∀ p : Space, C.axis i p = C.dir i k * p k

theorem standard_facing (w) (k) : (standard w).Facing k := by
  refine ⟨k,fun p => ?_⟩
  rw [standard_axis]
  simp [standard,basis]

theorem transversal {k} (f : C.Facing k) {j} (n : (C.walls j).n (basis k) ≠ 0)
    (p : Space) : (C.walls j).n p = (C.walls j).n (basis k) * p k := by
  obtain ⟨i,r⟩ := f
  have l : C.dir i k ≠ 0 := by
    have g := r (C.dir i)
    simp only [axis_dir,↓reduceIte] at g
    intro e
    simp [e] at g
  obtain ⟨j,u⟩ := j
  have m : C.dir j k ≠ 0 := by
    cases u <;> simpa [walls,axis_basis] using n
  have e : i = j := by
    by_contra a
    have s := r (C.dir j)
    rw [axis_dir,if_neg a] at s
    exact mul_ne_zero l m s.symm
  subst j
  cases u <;> simp [walls,axis_basis,r p]

theorem face_of_normal (k : Fin 3) (j) (n : ∀ p : Space,
    (C.walls j).n p = (C.walls j).n (basis k) * p k) : C.Facing k := by
  obtain ⟨j,u⟩ := j
  refine ⟨j,fun p => ?_⟩
  cases u <;> simpa [walls,axis_basis] using n p

variable {E : Type*} {D : E → Cube} {w : ℝ}

theorem aligned [Finite E] (h : Partition (standard w).walls (fun i => (D i).walls))
    (k : Fin 3) : ∀ i, (D i).Facing k := by
  refine h.alignment _ (basis k) ?_ ⟨(standard w).nonzero,fun i => (D i).nonzero⟩ ?_
  · intro p
    refine ⟨w-p k,fun t m => ?_⟩
    have d := ((standard_hit w _).mp m k).2
    simp [basis] at d
    linarith
  intro i g A a r s _ v t
  apply g
  refine (D i).face_of_normal k r (fun p => ?_)
  have m : (A s).n p = (A s).n (basis k) * p k := by
    rcases a with rfl|⟨j,n,rfl⟩
    · exact (standard w).transversal (standard_facing _ _) v p
    exact (D j).transversal n v p
  apply mul_left_cancel₀ v
  rw [← t p,m,mul_left_comm]

end Cube
end
end Xu.Dissection
