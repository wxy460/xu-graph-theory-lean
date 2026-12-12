import XuGraph.Chapter02.VectorCoordinates
import XuGraph.Chapter02.IntegralCycles
import XuGraph.Chapter02.TreeExchange

namespace Xu
open Matrix Finset
variable {V E I J : Type*}

noncomputable def realRows (A : Matrix I E ℤ) := A.map (Int.castRingHom ℝ)

abbrev StandardColumns [DecidableEq I] (A : Matrix I E ℤ) (idx : I → E) : Prop :=
  ∀ i j, A i (idx j) = if i = j then 1 else 0

theorem rows_independent [Fintype I] [DecidableEq I] {A : Matrix I E ℤ} {idx : I → E}
    (h : StandardColumns A idx) : LinearIndependent ℝ (realRows A).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c z i
  have eq := congrFun z (idx i)
  rw [Finset.sum_apply] at eq
  simpa [Matrix.row_def,realRows,h] using eq

theorem integer_expansion [Fintype I] {a : I → ℤ} {A : Matrix I E ℤ} {b : E → ℤ}
    (eq : ∀ e, ∑ i, a i * A i e = b e) (r : ℝ) :
    (fun i => r * (a i : ℝ)) ᵥ* realRows A = fun e => r * (b e : ℝ) := by
  funext e
  simp only [vecMul,dotProduct,realRows,map_apply,Int.coe_castRingHom,← eq e,
    Int.cast_sum,Int.cast_mul,mul_sum,mul_assoc]

theorem BasisMatrix.contains [Fintype I] {A : Matrix I E ℝ} {U : Submodule ℝ (E → ℝ)}
    (b : BasisMatrix A U) (a : I → ℝ) : a ᵥ* A ∈ U := by
  rw [← b.2,Submodule.mem_span_range_iff_exists_fun]
  exact ⟨a,(vecMul_eq_sum _ _).symm⟩

namespace DGraph
variable (D : DGraph V E) [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev PotentialRows (P : Matrix I V ℤ) (B : Matrix I E ℤ) : Prop :=
  ∀ i e, B i e = P i (D.tail e) - P i (D.head e)

abbrev CirculationRows (C : Matrix J E ℤ) : Prop :=
  ∀ j v, ∑ e, D.incidence v e * C j e = 0

omit [DecidableEq E] [Fintype E] [Fintype I] [DecidableEq I] in
theorem potential_rows {P : Matrix I V ℤ} {B : Matrix I E ℤ} (g : D.PotentialRows P B) (i : I) :
    (realRows B).row i ∈ D.cutSpace := by
  apply D.mem_cutSpace.mpr
  refine ⟨fun x => (P i x : ℝ),funext fun e => ?_⟩
  simp [potentialDiff,realRows,g]

omit [DecidableEq E] [Fintype V] [Fintype J] [DecidableEq J] in
theorem circulation_rows {C : Matrix J E ℤ} (g : D.CirculationRows C) (j : J) :
    (realRows C).row j ∈ D.cycleSpace :=
  D.mem_cycleSpace.mpr ((D.integral_balance (C j)).mpr (g j))

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem certified_tree {idx : I → E} {P : Matrix I V ℤ} {B : Matrix I E ℤ}
    (g : D.PotentialRows P B) (pivot : StandardColumns B idx) :
    (D.underlying.onEdges (univ.image idx)).Forest := by
  apply D.underlying.forest_on_iff.mpr
  intro e m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  let S := {v | P i v = P i (D.tail (idx i))}
  refine ⟨S,fun a k => ?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp k
  rw [D.underlying.sides (show D.underlying.ends (idx j) = s(D.tail (idx j),D.head (idx j)) from rfl)]
  by_cases eq : idx j = idx i
  · rw [eq,eq_self,iff_true]
    have diff := (g i (idx i)).symm.trans ((pivot i i).trans (if_pos rfl))
    exact fun p => one_ne_zero (diff.symm.trans (sub_eq_zero.mpr (p.mp rfl).symm))
  have n : i ≠ j := fun t => eq (congrArg idx t.symm)
  have diff := sub_eq_zero.mp ((g i (idx j)).symm.trans ((pivot i j).trans (if_neg n)))
  simp [S,diff,eq]

omit [DecidableEq V] [Fintype E] in
theorem check_spanning {idx : I → E} {P : Matrix I V ℤ} {B : Matrix I E ℤ}
    (g : D.PotentialRows P B) (pivot : StandardColumns B idx)
    (size : (univ.image idx).card + 1 = Fintype.card V) :
    D.underlying.SpanningTree (univ.image idx) :=
  D.underlying.tree_of_forest_size (D.certified_tree g pivot) size

theorem check_bases {idx : I → E} {outside : J → E} {P : Matrix I V ℤ}
    {B : Matrix I E ℤ} {C : Matrix J E ℤ}
    (g : D.PotentialRows P B) (pi : StandardColumns B idx)
    (f : D.CirculationRows C) (pj : StandardColumns C outside)
    (size : (univ.image idx).card + 1 = Fintype.card V)
    (ni : Fintype.card V - 1 = Fintype.card I)
    (nj : Fintype.card E + 1 - Fintype.card V = Fintype.card J) :
    BasisMatrix (realRows B) D.cutSpace ∧ BasisMatrix (realRows C) D.cycleSpace ∧
      BasisMatrix (stack (realRows B) (realRows C)) ⊤ := by
  have t := D.check_spanning g pi size
  have one := D.underlying.connected_iff_one.mp (D.underlying.spanning_tree_iff.mp ⟨_,t⟩)
  rw [D.component_count_underlying] at one
  have b := BasisMatrix.of_dimension (rows_independent pi) (D.potential_rows g) (by
    rw [D.cut_dimension,one];exact ni)
  have c := BasisMatrix.of_dimension (rows_independent pj) (D.circulation_rows f) (by
    rw [D.cycle_dimension,one];exact nj)
  exact ⟨b,c,b.stacked c D.direct_sum⟩

end DGraph
end Xu
