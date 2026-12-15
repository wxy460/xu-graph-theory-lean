import XuGraph.Chapter07.CubePortCommon

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

def smallCycle : Fin 4 ≃ Word 2 := (Equiv.swap 2 3).trans short

theorem small_adj (i j : Fin 4) :
    (UGraph.cycleGraph 3).Adj i j ↔ (graph 2).Adj (smallCycle i) (smallCycle j) := by
  rw [Example.four,UGraph.asGraph_adj]
  revert i j
  decide +kernel

def localOrder (v : Word 4) : Word 2 ≃ Fin 4 :=
  smallCycle.symm.trans (Example.order true v)

theorem transport (p q : Example.V) :
    (Example.product true).Adj p q ↔
      (linked localOrder (graph 2)).Adj (p.1,smallCycle p.2) (q.1,smallCycle q.2) := by
  obtain ⟨w,j⟩ := q
  rw [Example.product,link,link,small_adj]
  simp only [beyond,localOrder,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.symm_trans_apply,
    Equiv.symm_symm,Prod.mk.injEq,Equiv.apply_eq_iff_eq]

theorem not_every_hierarchy : ¬HasModel (linked localOrder (graph 2)).Adj := by
  rintro ⟨Γ,g,⟨m⟩⟩
  exact Example.changed ⟨Γ,g,⟨m.relabel ((Equiv.refl _).prodCongr smallCycle) transport⟩⟩

theorem label_matters : HasModel figure728.Adj ∧
    ∃ P : Replacement.Ports (graph 4) (Word 2),
      ¬HasModel (Replacement.graph P (graph 2)).Adj :=
  ⟨six.1,ports localOrder,not_every_hierarchy⟩

end Network

end CubeRoutes

end
end Xu
