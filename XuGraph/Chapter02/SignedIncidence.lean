import XuGraph.Chapter02.MatrixTree
import XuGraph.Chapter01.BipartiteCriterion
import XuGraph.Chapter01.Boundary

namespace Xu
open Matrix Finset
variable {V E I : Type*}

theorem SignedUnit.prod [Fintype I] {s : I → ℝ} (h : ∀ i, SignedUnit (s i)) :
    SignedUnit (∏ i, s i) := by
  classical
  suffices ∀ S : Finset I, SignedUnit (∏ i ∈ S, s i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [SignedUnit]
  | @insert a S m ih => rw [prod_insert m];exact (h a).mul ih

theorem sign_rows_cols {A : Matrix V E ℝ} (h : TotallyUnimodular A) {s : V → ℝ}
    {t : E → ℝ} (a : ∀ x, SignedUnit (s x)) (b : ∀ y, SignedUnit (t y)) :
    TotallyUnimodular (Matrix.of fun i j => s i * (t j * A i j)) := by
  intro n f g u v
  apply signedUnit_iff.mp
  let M := A.submatrix f g
  let N := Matrix.of fun i j => t (g j) * M i j
  change SignedUnit (Matrix.of fun i j => s (f i) * N i j).det
  rw [det_mul_column]
  unfold N
  rw [det_mul_row]
  exact (SignedUnit.prod (fun i => a (f i))).mul
    ((SignedUnit.prod fun j => b (g j)).mul (signedUnit_iff.mpr (h n f g u v)))

theorem even_minor_singular [Fintype I] [DecidableEq I] [Nonempty I] (A : Matrix I I ℤ)
    (t : SignedUnit (A.det : ℝ)) (c : ∀ j, ∑ i, A i j = 2) : A.det = 0 := by
  obtain ⟨x⟩ := ‹Nonempty I›
  have v : A.det = 2 * ∑ k, A.adjugate k x := by
    calc
      _ = ∑ i, (A * A.adjugate) i x := by
        simp [Matrix.mul_adjugate,Matrix.one_apply]
      _ = ∑ k, (∑ i, A i k) * A.adjugate k x := by
        simp only [Matrix.mul_apply,sum_mul]
        rw [sum_comm]
      _ = _ := by simp only [c,mul_sum]
  rcases t with a|a|a
  · exact_mod_cast a
  · have b : A.det = 1 := by exact_mod_cast a
    omega
  have b : A.det = -1 := by exact_mod_cast a
  omega

namespace UGraph
variable (G : UGraph V E) [DecidableEq V]

noncomputable def unsigned := G.incidence.map (Nat.cast : ℕ → ℝ)

theorem total_of_bipartite (h : G.Bipartite) : TotallyUnimodular G.unsigned := by
  obtain ⟨f,_,proper⟩ := h
  let s : V → ℝ := fun x => if f x then 1 else -1
  have a (x : V) : SignedUnit (s x) := by cases e : f x <;> simp [s,e,SignedUnit]
  let D := G.orient fun _ => false
  have eq : G.unsigned = Matrix.of fun i j => s i * (s (D.tail j) * D.realIncidence i j) := by
    ext x e
    have be : G.ends e = s(D.tail e,D.head e) :=
      congrArg (fun H : UGraph V E => H.ends e) (show D.underlying = G from G.orient_valid _).symm
    have d := proper _ _ ⟨e,be⟩
    have ne : D.tail e ≠ D.head e := fun t => d (congrArg _ t)
    simp only [unsigned,incidence,map_apply,of_apply,be,Sym2.mem_iff,
      DGraph.realIncidence,DGraph.incidence,Int.coe_castRingHom]
    by_cases r : D.tail e = x
    · subst x
      cases l : f (D.tail e) <;> simp [ne.symm,s,l]
    by_cases b : D.head e = x
    · subst x
      cases l : f (D.tail e) <;> cases m : f (D.head e) <;> simp_all [s]
    simp [r,b,Ne.symm r,Ne.symm b]
  rw [eq]
  exact sign_rows_cols D.incidence_total a (fun e => a (D.tail e))

end UGraph
end Xu
