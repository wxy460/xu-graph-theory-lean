import XuGraph.Chapter01.ShiftRoot

namespace Xu
open Matrix Polynomial Finset Spectrum
namespace Spectrum
variable {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ)

theorem constant_split (i : V) {r : ℂ}
    (eig : A *ᵥ (fun _ => 1) = r • (fun _ : V => (1:ℂ))) :
    A.charpoly.roots = r ::ₘ (complementBlock A i (fun _ => 1)).charpoly.roots := by
  have split := split_along A i (fun _ => 1) one_ne_zero eig 1
  rw [pow_one,pow_one,pow_one] at split
  rw [split,roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (X_sub_C_ne_zero _)),
    roots_X_sub_C,add_comm,Multiset.singleton_add]

theorem complement_shift (i : V) :
    complementBlock (A+J V) i (fun _ => 1) = complementBlock A i (fun _ => 1) := by
  let P := (1 : Matrix V V ℂ).updateCol i (fun _ => 1)
  have unit : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    unfold P
    rw [← cramer_apply,cramer_one]
    exact one_ne_zero
  have column : P *ᵥ Pi.single i 1 = fun _ => 1 := by rw [mulVec_single_one];ext;simp [P]
  have eq : P⁻¹ *ᵥ (fun _ => 1) = Pi.single i 1 := by
    rw [← column,mulVec_mulVec,nonsing_inv_mul P unit,one_mulVec]
  have z (x : {w : V // w ≠ i}) (y : V) : (P⁻¹ * J V) x.val y = 0 := by
    change (P⁻¹ *ᵥ (fun _ => 1)) x.val = 0
    rw [eq,Pi.single_apply,if_neg x.property]
  ext x y
  change (P⁻¹ * (A+J V) * P) x.val y.val = (P⁻¹ * A * P) x.val y.val
  rw [mul_add,add_mul,Matrix.add_apply,Matrix.mul_apply (M := P⁻¹ * J V)]
  simp [z x]

theorem principal_simple [Nonempty V] {r : ℂ}
    (eig : A *ᵥ (fun _ => 1) = r • (fun _ : V => (1:ℂ)))
    (ne : r ∉ (A+J V).charpoly.roots) : A.charpoly.roots.count r = 1 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have shift : (A+J V) *ᵥ (fun _ => 1) = (r+Fintype.card V) • (fun _ : V => (1:ℂ)) := by
    rw [add_mulVec,eig,vector_J,add_smul]
    ext
    simp
  rw [constant_split _ i shift,complement_shift] at ne
  have absent : r ∉ (complementBlock A i (fun _ => 1)).charpoly.roots :=
    fun m => ne (Multiset.mem_cons_of_mem m)
  rw [constant_split A i eig,Multiset.count_cons_self,Multiset.count_eq_zero.mpr absent]

end Spectrum
namespace DGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E)

theorem principal_multiplicity {d : ℕ} (s : D.Strong) (reg : ∀ x, D.outDegree x = d) :
    (Spectrum.spectrum D.adjMatrix).count (d:ℂ) = 1 := by
  haveI := D.vertices
  exact principal_simple (liftNat D.adjMatrix)
    (constant_vector (fun i => (D.adj_row i).trans (reg i)) 1) (D.shifted_nonroot s reg)

end DGraph
end Xu
