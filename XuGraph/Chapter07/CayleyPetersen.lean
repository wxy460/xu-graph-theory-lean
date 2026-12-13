import XuGraph.Chapter07.CayleyRepresentation
import XuGraph.Chapter07.EdgeOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Petersen

theorem involution_fixed (p : petersen.pointGroup) (h : p*p = 1) : ∃ v, p.val v = v := by
  let q := pointIso p
  have t : q * q = 1 := by rw [← map_mul,h,map_one]
  by_cases e : ∀ i, q i = i
  · have b : p = 1 := pointIso.injective (by rw [map_one];exact Equiv.ext e)
    exact ⟨(false,0),by rw [b];rfl⟩
  push Not at e
  obtain ⟨i,ne⟩ := e
  obtain ⟨v,a⟩ := pairs_complete.2 i (q i) (Ne.symm ne)
  have b : q (q i) = i := congrArg (fun r : Equiv.Perm (Fin 5) => r i) t
  have c : move q v = p.val v := (move_spec q v).trans
    (congrArg (fun r : petersen.pointGroup => r.val v) (pointIso.symm_apply_apply p))
  refine ⟨v,?_⟩
  rw [← c,move,a]
  change labelOf s(q i,q (q i)) = _
  rw [b,Sym2.eq_swap,← a,labelOf_ends]

theorem non_cayley : ¬Cayley.HasModel petersen.Adj := by
  intro h
  obtain ⟨p,t,b⟩ := Cayley.even_free h (by decide)
  obtain ⟨v,e⟩ := involution_fixed p t
  exact b v e

theorem transitive_non_cayley : petersen.VertexTransitive ∧ ¬Cayley.HasModel petersen.Adj :=
  ⟨transitive,non_cayley⟩

end Petersen

end
end Xu
