import XuGraph.Chapter07.CayleyCyclic
import XuGraph.Chapter07.FourPairs

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Eight
open Multiplicative

abbrev AdditiveGroup := Fin 4 × Fin 2
def moves : Finset AdditiveGroup := {(1,0),(1,1),(2,0),(3,0),(3,1)}

theorem exclude : 1 ∉ addSteps moves := add_identity (by decide)
theorem closed : invSet (addSteps moves) = addSteps moves := by
  apply add_closed
  decide +kernel

def code (i : Fin 8) : AdditiveGroup :=
  ([(0,0),(1,0),(0,1),(1,1),(2,0),(3,0),(2,1),(3,1)] : List AdditiveGroup).get i

def decoding : Fin 8 ≃ AdditiveGroup :=
  Equiv.ofBijective code <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by unfold Function.Injective;decide +kernel,by simp [AdditiveGroup]⟩

theorem all_pairs (i j : Fin 8) : Circulant.eight.Adj i j ↔ -code i + code j ∈ moves := by
  rw [Circulant.adj]
  revert i j
  decide +kernel

theorem isomorphic : Circulant.eight.Isomorphic (undirected (addSteps moves) exclude closed) := by
  apply (UGraph.iso_iff (Circulant.simple_graph Circulant.no_zero).2
    (UGraph.asGraph_simple _).2).mpr
  refine ⟨decoding.trans ofAdd,fun i j => ?_⟩
  rw [all_pairs,UGraph.asGraph_adj]
  exact (add_arc moves (code i) (code j)).symm

end Eight

end Cayley

end
end Xu
