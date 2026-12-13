import XuGraph.Chapter07.DeletionOrbits
import XuGraph.Chapter07.OrientedCycleGroup

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph

theorem cycle_shift (n : ℕ) : (cycleGraph n).VertexTransitive :=
  fun i j => ⟨shift (j-i), sub_add_cancel j i⟩

theorem noninduced_counter :
    let D := cycleGraph 2
    D.Simple ∧ D.VertexTransitive ∧
      ∃ A B : Subgraph D.Inc, A.verts = {2}ᶜ ∧ B.verts = {2}ᶜ ∧
      Nat.card A.verts = D.order-1 ∧ Nat.card B.verts = D.order-1 ∧
      ¬(D.restrict A).Isomorphic (D.restrict B) := by
  let D := cycleGraph 2
  have n : ({2}ᶜ : Set (Fin 3)).Nonempty := ⟨0,by decide⟩
  let A := Subgraph.induced D.Inc {2}ᶜ n
  let B : Subgraph D.Inc := ⟨{2}ᶜ,∅,n,fun _ _ h => False.elim h⟩
  have h : (0 : Fin 3) ∈ A.edges := by
    change ∀ u, D.Inc 0 u → u ∈ ({2}ᶜ : Set (Fin 3))
    unfold Inc
    decide +kernel
  have m : Nat.card ↥({2}ᶜ : Set (Fin 3)) = D.order-1 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨⟨?_,fun _ _ e => congrArg Prod.fst e⟩,cycle_shift _,A,B,rfl,rfl,m,m,?_⟩
  · unfold Loop
    decide +kernel
  rintro ⟨p⟩
  exact (p.edge ⟨0,h⟩).property

end DGraph

end
end Xu
