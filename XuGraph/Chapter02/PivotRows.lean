import XuGraph.Chapter02.BasisMatrix

namespace Xu
open Matrix Finset
variable {E I J : Type*} {F : Finset E} {U W : Submodule ℝ (E → ℝ)}

noncomputable def stack (A : Matrix I E ℝ) (B : Matrix J E ℝ) : Matrix (I ⊕ J) E ℝ :=
  Matrix.of (Sum.elim A.row B.row)

theorem BasisMatrix.stacked [Fintype E] [Fintype I] [Fintype J] {A : Matrix I E ℝ}
    {B : Matrix J E ℝ} (a : BasisMatrix A U) (b : BasisMatrix B W) (d : IsCompl U W) :
    BasisMatrix (stack A B) ⊤ := by
  have dis : Disjoint (Submodule.span ℝ (Set.range A.row)) (Submodule.span ℝ (Set.range B.row)) := by
    rw [a.2,b.2];exact d.disjoint
  apply BasisMatrix.of_dimension (a.1.sum_type b.1 dis) (fun _ => Submodule.mem_top)
  rw [finrank_top,Fintype.card_sum,← Submodule.finrank_add_eq_of_isCompl d,← a.2,← b.2,
    finrank_span_eq_card a.1,finrank_span_eq_card b.1]

variable [DecidableEq E] {A : Matrix F E ℝ}

def IdentityBlock (A : Matrix F E ℝ) := ∀ i j : F, A i j.val = if i = j then 1 else 0

namespace IdentityBlock

theorem identity (h : IdentityBlock A) : columnsOn A F = 1 := by
  ext i j
  exact (h i j).trans Matrix.one_apply.symm

theorem recover (h : IdentityBlock A) (c : F → ℝ) (i : F) :
    (c ᵥ* A) i.val = c i := by
  change ∑ j : F, c j * A j i.val = c i
  unfold IdentityBlock at h
  simp [h]

theorem independent (h : IdentityBlock A) : LinearIndependent ℝ A.row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  have z : c ᵥ* A = 0 := by rw [vecMul_eq_sum];exact zero
  rw [← h.recover c i,z];rfl

theorem expand (h : IdentityBlock A) (b : BasisMatrix A U) {f : E → ℝ} (m : f ∈ U) :
    (fun i : F => f i.val) ᵥ* A = f := by
  rw [← b.2,Submodule.mem_span_range_iff_exists_fun] at m
  obtain ⟨c,z⟩ := m
  have eq : c ᵥ* A = f := by rw [vecMul_eq_sum];exact z
  rw [← eq,show (fun i : F => (c ᵥ* A) i.val) = c from funext (h.recover c)]

theorem coefficients (h : IdentityBlock A) {f : E → ℝ} (c : F → ℝ) (eq : c ᵥ* A = f) :
    ∀ i : F, c i = f i.val := fun i => (h.recover c i).symm.trans (congrFun eq _)

theorem determines (h : IdentityBlock A) (b : BasisMatrix A U) {f g : E → ℝ}
    (m : f ∈ U) (n : g ∈ U) (same : ∀ e ∈ F, f e = g e) : f = g := by
  have eq : (fun i : F => f i.val) = fun i : F => g i.val := funext fun i => same _ i.property
  exact (h.expand b m).symm.trans ((congrArg (· ᵥ* A) eq).trans (h.expand b n))

variable [Fintype E] {B : Matrix (↥(Fᶜ : Finset E)) E ℝ}

theorem split_columns (A : Matrix I E ℝ) (B : Matrix J E ℝ) (F : Finset E) (i : I) (j : J) :
    A.row i ⬝ᵥ B.row j =
    (∑ t : F, A i t.val * B j t.val) +
    (∑ t : ↥(Fᶜ : Finset E), A i t.val * B j t.val) := by
  rw [dotProduct,← sum_add_sum_compl F]
  congr 1
  · exact sum_subtype F (fun _ => Iff.rfl) (fun e => A i e * B j e)
  exact sum_subtype Fᶜ (fun _ => Iff.rfl) (fun e => A i e * B j e)

theorem opposite (a : IdentityBlock A) (b : IdentityBlock B)
    (orth : ∀ i j, A.row i ⬝ᵥ B.row j = 0) :
    columnsOn B F = -(columnsOn A Fᶜ)ᵀ ∧ columnsOn A Fᶜ = -(columnsOn B F)ᵀ := by
  have eq (i j) : B j i.val + A i j.val = 0 := by
    have e := orth i j
    rw [split_columns A B F] at e
    unfold IdentityBlock at a b
    simpa [a,b] using e
  constructor
  · ext j i
    exact eq_neg_of_add_eq_zero_left (eq i j)
  ext i j
  exact eq_neg_of_add_eq_zero_right (eq i j)

theorem block_form (a : IdentityBlock A) (b : IdentityBlock B) :
    (stack A B).submatrix id (Sum.elim (fun i : F => i.val) (fun j : ↥(Fᶜ : Finset E) => j.val)) =
      Matrix.fromBlocks 1 (columnsOn A Fᶜ) (columnsOn B F) 1 := by
  ext i j
  cases i <;> cases j
  · rename_i i j
    exact congrArg (fun M => M i j) a.identity
  · rfl
  · rfl
  rename_i i j
  exact congrArg (fun M => M i j) b.identity

end IdentityBlock
end Xu
