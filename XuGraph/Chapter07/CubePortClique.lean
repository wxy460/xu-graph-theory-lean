import XuGraph.Chapter07.CubePortDirect

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

def full (n : ℕ) [NeZero n] := linked (fun _ => Equiv.refl _) (Replacement.clique (Fin n))

def allMoves (n : ℕ) [NeZero n] := (univ : Finset (Z n)).erase 1

theorem free (i j : Fin n) :
    (Replacement.clique (Fin n)).Adj i j ↔ (ofAdd i)⁻¹ * ofAdd j ∈ allMoves n := by
  simp [Replacement.clique_adj,allMoves,inv_mul_eq_one]

def fullModel (n : ℕ) [NeZero n] : Model (full n).Adj ((Fin n → Z 2) ⋊[rotation n] Z n) :=
  tableModel ofAdd ofAdd.symm (allMoves n) (notMem_erase _ _) free

theorem fullMoves (n : ℕ) [NeZero n] :
    (fullModel n).steps.carrier = ↑(steps (rotation n) (axis 0) (allMoves n)) := rfl

theorem example748 (n : ℕ) [NeZero n] :
    HasModel (full n).Adj ∧ (full n).Connected ∧ (full n).Regular n ∧
      (full n).order = 2^n*n ∧ Generates (steps (rotation n) (axis 0) (allMoves n)) := by
  have c : (full n).Connected :=
    linked_connected _ (UGraph.complete_connected _ (Replacement.is_clique _))
  letI := Fintype.ofEquiv _ (fullModel n).label
  refine ⟨⟨_,_,⟨fullModel n⟩⟩,c,?_,by simp [UGraph.order],
    ((fullModel n).connected_iff _ (fullMoves n).symm).mp c⟩
  intro p
  rw [full,linked,Replacement.degree,UGraph.complete_degree _ (Replacement.is_clique _)]
  simp only [UGraph.order,Fintype.card_fin]
  exact Nat.sub_add_cancel (NeZero.pos n)

theorem problem747c {W : Type} {H : UGraph W F} (P : Replacement.Ports (graph n) W)
    (c : H.Complete) : HasModel (Replacement.graph P H).Adj :=
  ⟨_,_,⟨Model.renumber P (ports (fun _ => Equiv.refl _)) c
    (Replacement.is_clique _) (fullModel n)⟩⟩

theorem two_steps : Circulant.steps ({1} : Finset (Fin 2)) = {1} := by decide +kernel

theorem parallel : ¬(UGraph.cycleGraph 1).Simple ∧
    (Circulant.undirected {1} (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))).Complete := by
  constructor
  · intro s
    exact absurd (s.2 (show (UGraph.cycleGraph 1).ends 0 = (UGraph.cycleGraph 1).ends 1 from
      by decide +kernel)) (by decide)
  refine ⟨Circulant.simple_graph _,fun i j ne => ?_⟩
  rw [Circulant.adj]
  revert i j
  decide +kernel

end Network

end CubeRoutes

end
end Xu
