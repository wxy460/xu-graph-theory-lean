import XuGraph.Chapter02.BasisMatrix
import XuGraph.Chapter01.IncidenceCofactors

namespace Xu.DGraph
open Matrix Finset
variable {V E : Type*} (D : DGraph V E) [DecidableEq V] [Fintype V]

noncomputable def reducedIncidence (x : V) : Matrix (Cofactor.Rest x) E ℝ :=
  D.realIncidence.submatrix Subtype.val id

omit [Fintype V] in
theorem reduced_eq (x : V) :
    D.reducedIncidence x = (D.deleteRow x).map (Int.castRingHom ℝ) := rfl

theorem row_total : ∑ x, D.realIncidence.row x = 0 := by
  funext e
  rw [Finset.sum_apply]
  change (∑ x, ((D.incidence x e : ℤ) : ℝ)) = 0
  rw [← Int.cast_sum,D.incidence_sum,Int.cast_zero]

theorem row_eliminate {x y : V} (n : x ≠ y) (c : V → ℝ)
    (lin : D.realIncidence.row x =
      ∑ v ∈ (univ.erase y).erase x, c v • D.realIncidence.row v) :
    D.realIncidence.row y = ∑ v ∈ (univ.erase y).erase x,
      (-(1+c v)) • D.realIncidence.row v := by
  have h := D.row_total
  rw [← add_sum_erase _ _ (mem_univ y),
    ← add_sum_erase _ _ (show x ∈ univ.erase y by simp [n]),lin] at h
  simp only [neg_smul,add_smul,one_smul,sum_neg_distrib,sum_add_distrib]
  rw [add_comm (∑ v ∈ (univ.erase y).erase x, D.realIncidence.row v)]
  exact eq_neg_of_add_eq_zero_left h

theorem reduced_independent (h : D.Connected) (x : V) :
    LinearIndependent ℝ (D.reducedIncidence x).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro f zero v
  let g : V → ℝ := fun u => if m : u ≠ x then f ⟨u,m⟩ else 0
  have aux : ∑ u, g u • D.realIncidence.row u = 0 := by
    rw [← sum_erase_add _ _ (mem_univ x),
      sum_subtype (p := fun u => u ≠ x) (univ.erase x) (by simp)]
    have eq (i : Cofactor.Rest x) : g i = f i := dif_pos i.property
    simp only [eq,show g x = 0 by simp [g],zero_smul,add_zero]
    exact zero
  have k : g ∈ LinearMap.ker D.realIncidenceᵀ.mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose,vecMul_eq_sum]
    exact aux
  have s := (D.incidence_kernel g).mp k v.val x (h _ _)
  simpa [g,v.property] using s

theorem reduced_basis [Fintype E] (h : D.Connected) (x : V) :
    BasisMatrix (D.reducedIncidence x) D.cutSpace := by
  apply BasisMatrix.of_dimension (D.reduced_independent h x)
  · intro v
    rw [D.row_span]
    exact Submodule.subset_span ⟨v.val,rfl⟩
  change Module.finrank ℝ D.cutSpace = Fintype.card {v : V // ¬v = x}
  rw [D.cut_dimension,D.connected_iff_one.mp h,Fintype.card_subtype_compl (fun v => v = x)]
  simp [order]

end Xu.DGraph
