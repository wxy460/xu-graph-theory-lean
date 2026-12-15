import XuGraph.Chapter07.CliqueTables
import XuGraph.Chapter07.CayleyRegular

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

theorem regular_action [NeZero n] (P : Choice n) :
    let R := (graph P (clique (Fin n))).Adj
    (∃ H : Subgroup (relGroup R), ∃ p, Function.Bijective fun g : H => g.val.val p) ↔
      IsPrimePow (n+1) := by
  have d := is_clique (Fin n)
  have l : ∀ x, ¬(graph P (clique (Fin n))).Adj x x := by
    intro x
    rw [complete_rule P d]
    exact fun h => h.elim (fun t => t.2 rfl) (changes P x)
  have e : ∃ x y, (graph P (clique (Fin n))).Adj x y := by
    exact ⟨(0,0),next P (0,0),(complete_rule P d _ _).mpr (.inr rfl)⟩
  exact (Cayley.regular_iff l e).symm.trans (iff_power P)

theorem not_regular (P : Choice 5) :
    let R := (graph P (clique (Fin 5))).Adj
    ∀ (H : Subgroup (relGroup R)) (p : Fin 6 × Fin 5),
      ¬Function.Bijective fun g : H => g.val.val p :=
  fun H p h => six_fails ((regular_action P).mp ⟨H,p,h⟩)

end Double

end Replacement

end
end Xu
