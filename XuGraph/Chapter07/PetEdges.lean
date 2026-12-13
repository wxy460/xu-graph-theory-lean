import XuGraph.Chapter07.Semisymmetry

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Petersen

def send (e : Fin 3 × Fin 5) (x : Fin 5) : Fin 5 :=
  (![![0,1,2,3,4],![3,0,4,1,2],![0,3,2,4,1]] : Fin 3 → Fin 5 → Fin 5) e.1 x + e.2

theorem send_ok (e : Fin 3 × Fin 5) :
    Function.Bijective (send e) ∧
      (petersen.ends (0,0)).map (move (send e)) = petersen.ends e := by
  revert e
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem symmetric : petersen.SymmetricGraph := by
  have s (e) : petersen.EdgeSimilar (0,0) e := by
    let p := Equiv.ofBijective (send e) (send_ok e).1
    refine ⟨pointIso.symm p,?_⟩
    rw [← show move (send e) = ⇑(pointIso.symm p).val from funext (move_spec p)]
    exact (send_ok e).2
  have a := UGraph.EdgeSimilar.equivalence simple
  exact ⟨transitive,fun e f => a.trans (a.symm (s e)) (s f)⟩

theorem not_bipartite : ¬petersen.Bipartite := by
  rintro ⟨f,_,h⟩
  have n (i : Fin 5) : f (false,i) ≠ f (false,i+1) := h _ _ ⟨(0,i),rfl⟩
  have a (u v w : Bool) (x : u ≠ v) (y : v ≠ w) : u = w := by
    revert u v w;decide
  exact n 4 ((a _ _ _ (n 0) (n 1)).trans (a _ _ _ (n 2) (n 3))).symm

end Petersen

end
end Xu
