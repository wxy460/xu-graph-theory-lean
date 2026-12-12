import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Option

namespace Xu.Spectrum
open Matrix Polynomial
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ)

theorem eigenpair {r : ℂ} (h : r ∈ A.charpoly.roots) :
    ∃ v : V → ℂ, v ≠ 0 ∧ A *ᵥ v = r • v := by
  have he : Module.End.HasEigenvalue A.toLin' r := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    exact (mem_roots A.charpoly_monic.ne_zero).mp h
  obtain ⟨v,m,ne⟩ := he.exists_hasEigenvector
  exact ⟨v,ne,Module.End.mem_eigenspace_iff.mp m⟩

theorem eigen_root {r : ℂ} {v : V → ℂ} (ne : v ≠ 0) (e : A *ᵥ v = r • v) :
    r ∈ A.charpoly.roots := by
  rw [mem_roots A.charpoly_monic.ne_zero,← Matrix.charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.mpr e,ne⟩

def scalar (r : ℂ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ => r

theorem block_power (M : Matrix V V ℂ) (F : Matrix Unit V ℂ) (r : ℂ) (k : ℕ) :
    ∃ B : Matrix Unit V ℂ,
      (fromBlocks M 0 F (scalar r)) ^ k = fromBlocks (M ^ k) 0 B (scalar (r ^ k)) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    rw [pow_zero,pow_zero,pow_zero,show scalar 1 = 1 by ext; simp [scalar],fromBlocks_one]
  | succ k ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B * M + scalar (r ^ k) * F,?_⟩
    have mul : scalar (r ^ k) * scalar r = scalar (r ^ (k+1)) := by
      ext
      simp [Matrix.mul_apply,scalar,pow_succ]
    rw [pow_succ,h,fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,mul,pow_succ]

def complementBlock (i : V) (v : V → ℂ) :
    Matrix {w : V // w ≠ i} {w : V // w ≠ i} ℂ :=
  let P := (1 : Matrix V V ℂ).updateCol i v
  (P⁻¹ * A * P).submatrix Subtype.val Subtype.val

theorem split_along (i : V) (v : V → ℂ) (hi : v i ≠ 0) {r : ℂ}
    (eig : A *ᵥ v = r • v) (k : ℕ) :
    (A^k).charpoly = (complementBlock A i v ^ k).charpoly * (X - C (r^k)) := by
  let P := (1 : Matrix V V ℂ).updateCol i v
  have unit : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    unfold P
    rw [← cramer_apply,cramer_one]
    exact hi
  let B := P⁻¹ * A * P
  let I := {w : V // w ≠ i}
  let M : Matrix I I ℂ := B.submatrix Subtype.val Subtype.val
  let F := Matrix.of (fun _ : Unit => fun j : I => B i j.val)
  let e : (I ⊕ Unit) ≃ V :=
    (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i)
  have he : P *ᵥ Pi.single i 1 = v := by
    rw [mulVec_single_one]
    ext
    simp [P]
  have col : B.col i = r • (Pi.single i 1 : V → ℂ) := by
    rw [← mulVec_single_one]
    unfold B
    rw [← mulVec_mulVec,he,← mulVec_mulVec,eig,mulVec_smul]
    conv_lhs => rhs; rhs; rw [← he]
    rw [mulVec_mulVec,nonsing_inv_mul P unit,one_mulVec]
  have block : reindexAlgEquiv ℂ ℂ e.symm B = fromBlocks M 0 F (scalar r) := by
    ext a b
    cases b with
    | inl b => cases a <;> rfl
    | inr b =>
      cases a with
      | inl a =>
        change B.col i a.val = 0
        rw [col,Pi.smul_apply,Pi.single_apply,if_neg a.property,smul_zero]
      | inr a =>
        change B.col i i = r
        rw [col,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  change (A^k).charpoly = (M^k).charpoly * (X - C (r^k))
  have power : B ^ k = P⁻¹ * A ^ k * P := by
    induction k with
    | zero => rw [pow_zero,pow_zero,mul_one,nonsing_inv_mul P unit]
    | succ k ih =>
      rw [pow_succ,pow_succ,ih]
      unfold B
      rw [← mul_assoc,← mul_assoc, mul_assoc (P⁻¹ * A ^ k) P P⁻¹,
        mul_nonsing_inv P unit,mul_one,mul_assoc P⁻¹ (A ^ k)]
  have char : (B ^ k).charpoly = (A ^ k).charpoly := by
    rw [power,charpoly_mul_comm,← mul_assoc,mul_nonsing_inv P unit,one_mul]
  obtain ⟨T,q⟩ := block_power M F r k
  rw [← char,← charpoly_reindex e.symm,← reindexAlgEquiv_apply ℂ ℂ,map_pow,block,q,
    charpoly_fromBlocks_zero₁₂]
  have scalar_eq (z) : (scalar z).charpoly = X - C z := by
    rw [Matrix.charpoly,det_unique,charmatrix_apply,diagonal_apply_eq]
    rfl
  rw [scalar_eq]

theorem split_eigenvalue [Nonempty V] :
    ∃ i : V, ∃ r : ℂ, ∃ M : Matrix {v : V // v ≠ i} {v : V // v ≠ i} ℂ,
      ∀ k : ℕ, (A ^ k).charpoly = (M ^ k).charpoly * (X - C (r ^ k)) := by
  obtain ⟨r,h⟩ := Module.End.exists_eigenvalue A.toLin'
  obtain ⟨v,m,ne⟩ := h.exists_hasEigenvector
  have eig : A *ᵥ v = r • v := Module.End.mem_eigenspace_iff.mp m
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact ⟨i,r,complementBlock A i v,split_along A i v hi eig⟩

theorem roots_power (k : ℕ) :
    (A ^ k).charpoly.roots = A.charpoly.roots.map (fun r => r ^ k) := by
  suffices ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] (M : Matrix W W ℂ),
      Fintype.card W ≤ n →
      (M ^ k).charpoly.roots = M.charpoly.roots.map (fun r => r ^ k) from
    this _ A le_rfl
  intro n
  induction n with
  | zero =>
    intro W inst dec M h
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [charpoly_isEmpty]
  | succ n ih =>
    intro W inst dec M h
    rcases isEmpty_or_nonempty W with emp|non
    · simp [charpoly_isEmpty]
    obtain ⟨i,r,B,eq⟩ := split_eigenvalue M
    have roots (j : ℕ) :
        (M ^ j).charpoly.roots = (B ^ j).charpoly.roots + {r ^ j} := by
      rw [eq j,roots_mul (mul_ne_zero (B ^ j).charpoly_monic.ne_zero (X_sub_C_ne_zero _)),
        roots_X_sub_C]
    have r1 := roots 1
    rw [pow_one,pow_one,pow_one] at r1
    have lt := Fintype.card_subtype_lt (p := fun w => w ≠ i) (x := i) (not_not.mpr rfl)
    rw [roots k,r1,Multiset.map_add,Multiset.map_singleton,ih B (Nat.le_of_lt_succ (lt.trans_le h))]

theorem trace_power (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map (fun r => r ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly,roots_power]

theorem root_count : A.charpoly.roots.card = Fintype.card V := by
  rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)|>.symm,
    Matrix.charpoly_natDegree_eq_dim]

theorem power_vector {v : V → ℂ} {r : ℂ} (h : A *ᵥ v = r • v) (k : ℕ) :
    A ^ k *ᵥ v = (r ^ k) • v := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mulVec,one_smul]
  | succ k ih =>
    rw [pow_succ,← mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ']


end
end Xu.Spectrum
