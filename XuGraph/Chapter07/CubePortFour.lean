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

def enlarged := linked (fun _ => short.symm) (Replacement.clique (Word 2))

theorem enlarged_facts : HasModel enlarged.Adj ∧ enlarged.Connected ∧
    enlarged.Regular 4 ∧ enlarged.order = 64 ∧ enlarged.size = 128 := by
  have r : enlarged.Regular 4 := by
    intro p
    rw [enlarged,linked,Replacement.degree,UGraph.complete_degree _ (Replacement.is_clique _)]
    simp [UGraph.order,Word]
  have n : enlarged.order = 64 := by simp [UGraph.order,Word]
  have count := UGraph.regular_count _ r
  rw [n] at count
  exact ⟨problem747c (n := 4) _ (Replacement.is_clique _),
    linked_connected _ (UGraph.complete_connected _ (Replacement.is_clique _)),r,n,by omega⟩

def neighborsFull (p : Index 16 4) : List (Index 16 4) :=
  [(p.1,p.2+1),(p.1,p.2+2),(p.1,p.2+3),(four.symm (flip p.2 (four p.1)),p.2)]

theorem checkFull (p q : Index 16 4) :
    enlarged.Adj (four p.1,short p.2) (four q.1,short q.2) ↔ q ∈ neighborsFull p := by
  have h : ∀ i j : Fin 4, i ≠ j ↔ j = i+1 ∨ j = i+2 ∨ j = i+3 := by decide +kernel
  obtain ⟨a,i⟩ := p
  obtain ⟨b,j⟩ := q
  simp only [enlarged,same_order,Replacement.clique_adj,neighborsFull,four.apply_eq_iff_eq,
    short.apply_eq_iff_eq,Ne,Equiv.symm_apply_apply,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,Equiv.eq_symm_apply]
  have := h i j
  grind

end Network

end CubeRoutes

end
end Xu
