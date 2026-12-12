import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset

namespace Xu.Binet
open Matrix Finset Function
variable {R I E : Type*} [CommRing R] [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem expansion (A : Matrix I E R) (B : Matrix E I R) :
    (A * B).det = ∑ f : I → E with Injective f, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  have eq : (A * B).det = ∑ f : I → E, (A.submatrix id f).det * ∏ i, B (f i) i := by
    simp only [det_apply',mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ,
      sum_mul,submatrix_apply,id_eq,prod_mul_distrib,mul_assoc]
    rw [sum_comm]
  rw [eq]
  symm
  apply sum_subset (filter_subset _ _)
  intro f _ h
  have n : ¬ Injective f := by simpa using h
  obtain ⟨i,j,e,k⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    unfold Injective at n
    push Not at n
    exact n
  rw [det_zero_of_column_eq (M := A.submatrix id f) k (fun _ => by simp [e]),zero_mul]

theorem cauchy_binet (A : Matrix I E R) (B : Matrix E I R) :
    (A * B).det = ∑ S ∈ (univ : Finset E).powersetCard (Fintype.card I),
      ((A.submatrix id (Subtype.val : S → E)) * B.submatrix Subtype.val id).det := by
  classical
  rw [expansion]
  have maps : ∀ f ∈ (univ : Finset (I → E)).filter Injective,
      univ.image f ∈ (univ : Finset E).powersetCard (Fintype.card I) := by
    intro f m
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_image_of_injective _ (mem_filter.mp m).2,card_univ]⟩
  rw [← sum_fiberwise_of_maps_to (g := fun f => univ.image f) maps]
  refine sum_congr rfl fun S s => ?_
  rw [expansion]
  symm
  apply sum_bij (fun g _ => fun i => (g i).val)
  · intro g m
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Subtype.val_injective.comp (mem_filter.mp m).2⟩,?_⟩
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => (g i).property) ?_
    change S.card ≤ (univ.image (Subtype.val ∘ g)).card
    rw [card_image_of_injective _ (Subtype.val_injective.comp (mem_filter.mp m).2),card_univ,
      (mem_powersetCard.mp s).2]
  · exact fun a _ b _ h => funext fun i => Subtype.ext (congrFun h i)
  · intro f m
    obtain ⟨u,e⟩ := mem_filter.mp m
    let g : I → S := fun i => ⟨f i,e ▸ mem_image_of_mem f (mem_univ i)⟩
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,fun _ _ h => (mem_filter.mp u).2 (congrArg Subtype.val h)⟩,rfl⟩
  · exact fun _ _ => rfl

theorem gram (A : Matrix I E R) :
    (A * Aᵀ).det = ∑ S ∈ (univ : Finset E).powersetCard (Fintype.card I),
      (A.submatrix id (Subtype.val : S → E) * (A.submatrix id Subtype.val)ᵀ).det :=
  cauchy_binet A Aᵀ

theorem minor_square {J : Type*} [Fintype J] (M : Matrix I J R) (q : I ≃ J) :
    (M * Mᵀ).det = (M.submatrix id q).det ^ 2 := by
  have eq : M * Mᵀ = M.submatrix id q * (M.submatrix id q)ᵀ :=
    (submatrix_mul_equiv M Mᵀ id q id).symm
  rw [eq,det_mul,det_transpose,pow_two]

end Xu.Binet
