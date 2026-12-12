import XuGraph.Chapter03.Regions
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.LinearCombination

namespace Xu.PlaneLog
open Set Metric Topology unitInterval
open Complex (exp log)
open scoped Real
noncomputable section

def period : ℂ := 2 * π * Complex.I

theorem period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem exp_period (n : ℤ) : exp (n * period) = 1 := by
  rw [Complex.exp_int_mul,period,Complex.exp_two_pi_mul_I,one_zpow]

theorem period_shift (z : ℂ) (n : ℤ) : exp (z + n * period) = exp z := by
  rw [Complex.exp_add,exp_period,mul_one]

theorem same_exp {x y : ℂ} (h : exp x = exp y) : ∃ n : ℤ, x = y + n * period :=
  Complex.exp_eq_exp_iff_exists_int.mp h

theorem log_unique {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (c : Continuous f) (d : Continuous g)
    (h : ∀ t, exp (f t) = exp (g t)) (x : X) (s : f x = g x) : f = g :=
  Complex.isCoveringMap_exp.eq_of_comp_eq c d
    (funext fun t => Subtype.ext (h t)) x s

theorem path_log {f : I → ℂ} (c : Continuous f) (n : ∀ t, f t ≠ 0)
    {a : ℂ} (e : exp a = f 0) :
    ∃ g : I → ℂ, Continuous g ∧ g 0 = a ∧ ∀ t, exp (g t) = f t := by
  let u : C(I,{z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t,n t⟩,c.subtype_mk _⟩
  obtain ⟨g,p,q⟩ := Complex.isCoveringMap_exp.exists_path_lifts u a (Subtype.ext e.symm)
  exact ⟨g,g.continuous,q,fun t => congrArg Subtype.val (congrFun p t)⟩

theorem whole_log {f : ℂ → ℂ} (c : Continuous f) (n : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z, exp (g z) = f z := by
  let u : C(ℂ,ℂ) := ⟨f,c⟩
  obtain ⟨g,⟨_,e⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts u
    (a₀ := 0) (Complex.exp_log (n 0)) n
  exact ⟨g,g.continuous,fun z => congrFun e z⟩

theorem extend {K : Set ℂ} (h : IsClosed K) {f : ℂ → ℂ} (c : ContinuousOn f K) :
    ∃ g : ℂ → ℂ, Continuous g ∧ EqOn g f K := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  letI : TietzeExtension ℂ := TietzeExtension.of_retract (⟨e,e.continuous⟩ : C(ℂ,ℝ × ℝ))
    ⟨e.symm,e.symm.continuous⟩ (ContinuousMap.ext (fun z => e.symm_apply_apply z))
  let u : C(K,ℂ) := ⟨_,continuousOn_iff_continuous_restrict.mp c⟩
  obtain ⟨g,q⟩ := u.exists_restrict_eq h
  exact ⟨g,g.continuous,fun z m => DFunLike.congr_fun q ⟨z,m⟩⟩

def HasLog (K : Set ℂ) (f : ℂ → ℂ) := ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ z ∈ K, exp (g z) = f z

variable {K : Set ℂ} {f g : ℂ → ℂ}

theorem HasLog.congr (a : HasLog K f) (e : EqOn f g K) : HasLog K g := by
  obtain ⟨l,c,t⟩ := a
  exact ⟨l,c,fun z m => (t z m).trans (e m)⟩

theorem HasLog.mul (a : HasLog K f) (b : HasLog K g) :
    HasLog K (fun z => f z * g z) := by
  obtain ⟨l,c,t⟩ := a
  obtain ⟨r,d,u⟩ := b
  exact ⟨fun z => l z + r z,c.add d,fun z m => by rw [Complex.exp_add,t z m,u z m]⟩

theorem HasLog.div (a : HasLog K f) (b : HasLog K g) :
    HasLog K (fun z => f z / g z) := by
  obtain ⟨l,c,t⟩ := a
  obtain ⟨r,d,u⟩ := b
  exact ⟨_,c.sub d,fun z m => by rw [Complex.exp_sub,t z m,u z m]⟩

theorem constant {a : ℂ} (n : a ≠ 0) : HasLog K (fun _ => a) :=
  ⟨fun _ => log a,continuousOn_const,fun _ _ => Complex.exp_log n⟩

theorem near_one (c : ContinuousOn f K) (h : ∀ z ∈ K, ‖f z - 1‖ < 1) : HasLog K f := by
  have p : ∀ z ∈ K, 0 < (f z).re := by
    intro z m
    have q := (neg_lt_of_abs_lt ((Complex.abs_re_le_norm (f z - 1)).trans_lt (h z m)))
    rw [Complex.sub_re,Complex.one_re] at q
    linarith
  exact ⟨_,c.clog (fun z m => .inl (p z m)),fun z m => Complex.exp_log
    (fun e => (p z m).ne (by simp [e]))⟩

def puncture (a z : ℂ) := z - a

theorem puncture_ne {z a : ℂ} (m : z ∈ K) (n : a ∉ K) : puncture a z ≠ 0 :=
  sub_ne_zero.mpr (fun e => n (e ▸ m))

theorem puncture_continuous (a : ℂ) : Continuous (puncture a) :=
  continuous_id.sub continuous_const

end
end Xu.PlaneLog
