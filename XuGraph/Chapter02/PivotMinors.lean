import XuGraph.Chapter02.MatrixTree
import XuGraph.Chapter02.PivotRows

namespace Xu
open Matrix Finset Function
variable {I E V : Type*} [Fintype I] [DecidableEq I]

theorem SignedUnit.integral {x : ℝ} (h : SignedUnit x) : ∃ y : ℤ, (y : ℝ) = x := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  exact ⟨-1,by simp⟩

theorem integral_minor {A : Matrix I I ℝ} (h : ∀ i j, SignedUnit (A i j)) :
    ∃ z : ℤ, (z : ℝ) = A.det := by
  choose f e using fun i j => (h i j).integral
  let B := Matrix.of f
  have eq : B.map (Int.castRingHom ℝ) = A := by ext i j; exact e i j
  exact ⟨B.det,by rw [← integer_det,eq]⟩

theorem unit_minor {A B : Matrix I I ℝ} (a : ∀ i j, SignedUnit (A i j))
    (b : ∀ i j, SignedUnit (B i j)) (e : A.det * B.det = 1) :
    SignedUnit A.det := by
  obtain ⟨x,h⟩ := integral_minor a
  obtain ⟨y,k⟩ := integral_minor b
  rw [← h,← k] at e
  have one : x*y = 1 := by exact_mod_cast e
  rcases Int.eq_one_or_neg_one_of_mul_eq_one one with rfl|rfl
  · exact .inr (.inl (by simpa using h.symm))
  exact .inr (.inr (by simpa using h.symm))

theorem complete_rows {A : Matrix I E ℝ} (u : RowUnimodular A) (p : I → E)
    (b : ∀ i j, A i (p j) = if i = j then 1 else 0) :
    TotallyUnimodular A := by
  classical
  intro k f g hf _
  let K := {i : I // i ∉ Set.range f}
  let q : (Fin k ⊕ K) ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl K)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  let l : Fin k ⊕ K → E := Sum.elim g (fun i => p i.val)
  let M := A.submatrix id (l ∘ q.symm)
  let C : Matrix K (Fin k) ℝ := A.submatrix Subtype.val g
  have eq : M.submatrix q q = fromBlocks (A.submatrix f g) 0 C 1 := by
    ext i j
    rw [submatrix_apply,show M (q i) (q j) = A (q i) (l (q.symm (q j))) from rfl,
      q.symm_apply_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change A (f i) (p j.val) = 0
        rw [b,if_neg (fun e => j.property ⟨i,e⟩)]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change A i.val (p j.val) = (1 : Matrix K K ℝ) i j
        simp only [b,one_apply,Subtype.val_inj]
  have m : SignedUnit M.det := u _
  rw [← det_submatrix_equiv_self q,eq,det_fromBlocks_zero₁₂,det_one,mul_one] at m
  exact signedUnit_iff.mp m

namespace IdentityBlock
variable [DecidableEq E] {F S : Finset E} {A : Matrix F E ℝ} {B : Matrix S E ℝ}
    {U : Submodule ℝ (E → ℝ)}

theorem exchange (a : IdentityBlock A) (c : BasisMatrix A U)
    (b : IdentityBlock B) (d : BasisMatrix B U) (q : F ≃ S) :
    A.submatrix id (fun i => (q i).val) * B.submatrix q (Subtype.val : F → E) = 1 := by
  ext i j
  rw [mul_apply,one_apply,← a i j]
  have h := congrFun (b.expand d (c.row_mem i)) j.val
  exact (q.sum_comp (fun k : S => A i k.val * B k j.val)).trans h

theorem determinant_product (a : IdentityBlock A) (c : BasisMatrix A U)
    (b : IdentityBlock B) (d : BasisMatrix B U) (q : F ≃ S) :
    (A.submatrix id (fun i => (q i).val)).det * (B.submatrix q (Subtype.val : F → E)).det = 1 := by
  rw [← det_mul,a.exchange c b d q,det_one]

theorem row_units (a : IdentityBlock A) (c : BasisMatrix A U)
    (signs : ∀ i j, SignedUnit (A i j))
    (exists_basis : ∀ S : Finset E, S.card = F.card → LinearIndependent ℝ (columnsOn A S).col →
      ∃ B : Matrix S E ℝ, IdentityBlock B ∧ BasisMatrix B U ∧ ∀ i j, SignedUnit (B i j)) :
    RowUnimodular A := by
  intro f
  by_cases z : (A.submatrix id f).det = 0
  · exact .inl z
  have inj : Injective f := by
    intro i j eq
    by_contra n
    exact z (det_zero_of_column_eq n (fun _ => by simp [eq]))
  let S := univ.image f
  have size : S.card = F.card := by
    rw [show S = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  let g : F → S := fun i => ⟨f i,mem_image_of_mem _ (mem_univ i)⟩
  let q : F ≃ S := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ e => inj (congrArg Subtype.val e),by simp [size]⟩)
  obtain ⟨B,b,d,t⟩ := exists_basis S size ((selected_columns S q).mp z)
  exact unit_minor (fun i j => signs i (f j)) (fun i j => t (q i) j.val)
    (a.determinant_product c b d q)

end IdentityBlock
end Xu
