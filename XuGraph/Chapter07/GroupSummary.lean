import XuGraph.Chapter07.FruchtTheorem
import XuGraph.Chapter07.Symmetry
import XuGraph.Chapter01.ComponentCounts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Cayley.Frucht

universe u
theorem directed (Γ : Type u) [Group Γ] [Finite Γ] :
    ∃ (V E : Type u) (D : DGraph V E),
      D.FiniteGraph ∧ D.Simple ∧ Nonempty (D.pointGroup ≃* Γ) := by
  obtain ⟨V,E,G,⟨fv,fe⟩,s,i⟩ := frucht Γ
  exact ⟨_,_,G.symmetric,⟨fv,inferInstance⟩,G.symmetric_simple s,by rwa [← G.symmetric_group]⟩

def allSteps (Γ : Type*) [Group Γ] [Fintype Γ] := (univ : Finset Γ).erase 1

theorem all_colors (Γ : Type*) [Group Γ] [Fintype Γ] :
    let S := (univ : Finset Γ).erase 1
    Nat.card (colorGroup S) = Fintype.card Γ ∧
    Nat.card (digraph S).pointGroup = (Fintype.card Γ).factorial := by
  intro S
  constructor
  · rw [← Nat.card_congr (colorIso (generates_all Γ)).toEquiv,Nat.card_eq_fintype_card]
  have c : (digraph S).Complete := by
    refine ⟨Cayley.simple (by simp [S]),?_⟩
    intro x y d
    rw [arc,mem_erase,ne_eq,inv_mul_eq_one]
    exact ⟨d,mem_univ _⟩
  exact (DGraph.full_card c.1).mpr (.inl c)

theorem six_three :
    let S := allSteps (Multiplicative (Fin 3))
    Nat.card (digraph S).pointGroup = 6 ∧ Nat.card (colorGroup S) = 3 := by
  have h := all_colors (Multiplicative (Fin 3))
  exact ⟨h.2,h.1⟩

end Cayley.Frucht

end
end Xu
