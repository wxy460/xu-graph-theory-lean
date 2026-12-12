import XuGraph.Chapter01.CompleteSpectrum
import XuGraph.Chapter01.WhitneySmall

namespace Xu
open Spectrum Matrix Polynomial

namespace MatrixExamples

def diamond : DGraph (Fin 6) (Fin 6) :=
  ⟨inferInstance,![(0,1),(0,2),(1,3),(2,3),(1,4),(2,5)]⟩

def triangles : DGraph (Fin 6) (Fin 7) :=
  ⟨inferInstance,![(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(4,5)]⟩

theorem strictly_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (strict : ∀ i j, j ≤ i → A i j = 0) :
    characteristic A = X^n ∧ Spectrum.spectrum A = Multiset.replicate n 0 := by
  have t : (liftNat A).BlockTriangular id :=
    fun i j h => by rw [lift_entry,strict i j (le_of_lt h),Nat.cast_zero]
  have cp : characteristic A = X^n := by
    rw [characteristic,Matrix.charpoly_of_upperTriangular _ t]
    simp [lift_entry,fun i => strict i i le_rfl]
  refine ⟨cp,?_⟩
  rw [Spectrum.spectrum,cp,roots_X_pow]
  clear A strict t cp
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,Multiset.replicate_succ,ih,add_comm];rfl

theorem diamond_spectrum : characteristic diamond.adjMatrix = X^6 ∧
    Spectrum.spectrum diamond.adjMatrix = Multiset.replicate 6 0 :=
  strictly_upper _ (by decide +kernel)

theorem triangles_spectrum : characteristic triangles.adjMatrix = X^6 ∧
    Spectrum.spectrum triangles.adjMatrix = Multiset.replicate 6 0 :=
  strictly_upper _ (by decide +kernel)

theorem diamond_powers : (diamond.adjMatrix ^ 2) 0 3 = 2 ∧ diamond.adjMatrix ^ 3 = 0 := by
  constructor
  · decide +kernel
  apply Matrix.ext
  decide +kernel

theorem triangle_powers :
    (triangles.adjMatrix ^ 3) 0 5 = 1 ∧ triangles.adjMatrix ^ 4 = 0 := by
  constructor
  · decide +kernel
  apply Matrix.ext
  decide +kernel

open UGraph.Whitney

theorem isolated_edge_polynomial :
    characteristic edgeOnly.adjMatrix = X^2-1 ∧
      (characteristic edgeOnly.adjMatrix).coeff 0 = -1 := by
  have eq : edgeOnly.adjMatrix = !![0,1;1,0] := by apply Matrix.ext;decide
  have cp : characteristic edgeOnly.adjMatrix = X^2-1 := by
    rw [characteristic,Matrix.charpoly,Matrix.det_fin_two]
    simp [lift_entry,eq,pow_two]
  rw [cp]
  simp

open scoped Classical in
theorem missing_two_regular (H : Subgraph edgeOnly.Inc) :
    ¬∀ x ∈ H.verts, (∑ e : Unit, if e ∈ H.edges then UGraph.multiplicity x (edgeOnly.ends e) else 0) = 2 := by
  intro h
  obtain ⟨x,m⟩ := H.nonempty
  have val := h x m
  have one : ∀ a : Fin 2, UGraph.multiplicity a (edgeOnly.ends ()) = 1 := by decide
  simp only [Fintype.sum_unique,one] at val
  split at val <;> contradiction

end MatrixExamples
end Xu
