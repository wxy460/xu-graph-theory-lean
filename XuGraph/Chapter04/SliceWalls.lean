import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Xu.Dissection
open Set Filter
open scoped Topology
noncomputable section
variable {P I J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

structure Wall (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  n : P →ₗ[ℝ] ℝ
  c : ℝ

abbrev Body (P I : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] := I → Wall P

def ClosedRegion (A : Body P I) : Set P := {p | ∀ i, (A i).n p ≤ (A i).c}
def Core (A : Body P I) : Set P := {p | ∀ i, (A i).n p < (A i).c}

omit [FiniteDimensional ℝ P] in
theorem core_in {A : Body P I} : Core A ⊆ ClosedRegion A := fun _ h i => (h i).le

theorem closed (A : Body P I) : IsClosed (ClosedRegion A) := by
  rw [ClosedRegion,setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (A i).n.continuous_of_finiteDimensional continuous_const

theorem core_open [Finite I] (A : Body P I) : IsOpen (Core A) := by
  rw [Core,setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (A i).n.continuous_of_finiteDimensional continuous_const

theorem right_mem {U : Set ℝ} {t : ℝ} (o : IsOpen U) (m : t ∈ U) : ∃ r ∈ U, t < r :=
  (((frequently_gt_nhds t).and_eventually (show ∀ᶠ r in 𝓝 t, r ∈ U from o.mem_nhds m)).exists.imp
    fun _ h => h.symm)

omit [FiniteDimensional ℝ P] in
theorem dense_avoid (W : Wall P) : Dense {p | W.n ≠ 0 → W.n p ≠ W.c} := by
  by_cases a : W.n = 0
  · simp [a]
  have onto : Function.Surjective W.n := by
    obtain ⟨x,m⟩ : ∃ x, W.n x ≠ 0 := by
      by_contra! n
      exact a (LinearMap.ext n)
    intro b
    exact ⟨(b / W.n x) • x,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ m]⟩
  rw [dense_iff_inter_open]
  intro U o b
  obtain ⟨_,d,⟨x,l,rfl⟩⟩ := (dense_compl_singleton W.c).exists_mem_open
    (W.n.isOpenMap_of_finiteDimensional onto U o) (b.image W.n)
  exact ⟨x,l,fun _ => d⟩

theorem avoiding [CompleteSpace P] [Finite I] (W : Body P I) {U : Set P}
    (o : IsOpen U) (ne : U.Nonempty) :
    ∃ p ∈ U, ∀ i, (W i).n ≠ 0 → (W i).n p ≠ (W i).c := by
  let A (i : I) := {p | (W i).n ≠ 0 → (W i).n p ≠ (W i).c}
  have k (i) : IsOpen (A i) := by
    by_cases a : (W i).n = 0
    · simp [A,a]
    simp only [A,a,ne_eq,not_false_eq_true,true_implies]
    exact isOpen_ne_fun (W i).n.continuous_of_finiteDimensional continuous_const
  obtain ⟨p,u,m⟩ := (dense_iInter_of_isOpen k (fun i => dense_avoid (W i))).inter_open_nonempty U o ne
  exact ⟨p,u,mem_iInter.mp m⟩

def eliminate (d : P) (a b : Wall P) : Wall P :=
  ⟨a.n d • b.n - b.n d • a.n,a.n d * b.c - b.n d * a.c⟩

theorem ordinary_line [CompleteSpace P] [Finite I] (W : Body P I) (d : P) {U : Set P}
    (o : IsOpen U) (ne : U.Nonempty) (nz : ∀ i, (W i).n ≠ 0) :
    ∃ p ∈ U, ∀ t : ℝ, ∀ i j, (W i).n (p+t • d) = (W i).c →
      (W j).n (p+t • d) = (W j).c →
      (W i).n d ≠ 0 ∧ (W j).n d ≠ 0 ∧
      ∀ z, (W i).n d * (W j).n z = (W j).n d * (W i).n z := by
  let B : Body P (I ⊕ I × I) := Sum.elim W fun e => eliminate d (W e.1) (W e.2)
  obtain ⟨p,m,k⟩ := avoiding B o ne
  refine ⟨p,m,fun t i j u v => ?_⟩
  have a (l) (h : (W l).n (p+t • d) = (W l).c) : (W l).n d ≠ 0 := by
    intro q
    have r : (W l).n p = (W l).c := by simpa [q] using h
    exact k (.inl l) (nz l) r
  refine ⟨a _ u,a _ v,fun z => ?_⟩
  have f : (eliminate d (W i) (W j)).n = 0 := by
    by_contra l
    apply k (.inr (i,j)) l
    change (W i).n d * (W j).n p - (W j).n d * (W i).n p =
      (W i).n d * (W j).c - (W j).n d * (W i).c
    rw [← u,← v,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  exact sub_eq_zero.mp (congrArg (fun l : P →ₗ[ℝ] ℝ => l z) f)

end
end Xu.Dissection
