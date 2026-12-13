import XuGraph.Chapter07.PrismHamilton
import XuGraph.Chapter07.BoxHamilton
import XuGraph.Chapter07.BoxCounter
import XuGraph.Chapter03.Wheels

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Direct

open UGraph
open scoped Fin.NatCast

theorem trace_segment : Boxes.Trace (pathGraph 1) := by
  refine ⟨0,1,?_⟩
  apply (Decision.span_iff (S := (pathGraph 1).step) (ends := (pathGraph 1).ends)
    (fun _ _ _ h => h)).mp
  exact ⟨.cons () (by exact ⟨0,rfl⟩) (.nil 1),by change ([0,1] : List (Fin 2)).Nodup;decide,
    by change ∀ v : Fin 2, v ∈ [0,1];decide⟩

theorem prism_cycle (n : ℕ) : (prism n).Hamiltonian :=
  Boxes.hamilton Boxes.Counter.line.1 (Wheel.simple_rim n)
    (.inr ⟨trace_segment,Wheel.rim_hamiltonian n⟩)

def swapBit (a : Site n) : Site n := (a.1+1,a.2)
def clock (a : Site n) : Site n := (a.1,a.2+1)
def back (a : Site n) : Site n := (a.1,a.2-1)

theorem one_direction (a b : Site n) :
    (cylinder n).Arc a b ↔ b = swapBit a ∨ b = clock a :=
  Boxes.torus_step a b

theorem two_directions (a b : Site n) :
    (prism n).Adj a b ↔ b = swapBit a ∨ b = clock a ∨ b = back a := by
  have h (u v : Fin 2) : (pathGraph 1).Adj u v ↔ v = u+1 := by
    revert u v
    unfold Adj
    decide +kernel
  rw [prism,cartesian_adj,h,Prism.rim_adj]
  simp only [swapBit,clock,back,Prod.ext_iff,eq_sub_iff_add_eq]
  grind

theorem backward_missing (a : Site n) : ¬(cylinder n).Arc a (back a) := by
  rw [one_direction]
  rintro (h|h)
  · have e : a.1 = a.1+1 := congrArg Prod.fst h
    simp at e
  have j : a.2-1 = a.2+1 := congrArg Prod.snd h
  exact Wheel.two_ne n a.2 (eq_sub_iff_add_eq.mp j.symm)

theorem directional (n : ℕ) :
    ¬Symmetric (cylinder n).Arc ∧ Symmetric (prism n).Adj := by
  refine ⟨fun h => backward_missing (n := n) (0,0) (h ?_),fun _ _ => (prism n).adj_symm⟩
  exact (one_direction _ _).mpr (Or.inr (by simp [clock,back]))

end Direct

end Cayley

end
end Xu
