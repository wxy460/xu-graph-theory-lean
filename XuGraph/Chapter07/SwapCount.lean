import XuGraph.Chapter07.SwapSign

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

variable [Fintype V]

def edgeSwap : Sym2 V → Perm V := Sym2.lift ⟨swap,swap_comm⟩

theorem size (a : Only S) : #(base S).edgeFinset = #S := by
  refine card_bij (fun e _ => edgeSwap e) ?_ ?_ ?_
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have p : (base S).Adj x y := SimpleGraph.mem_edgeFinset.mp h
      exact p.2
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h f
      induction f using Sym2.inductionOn with
      | _ z t =>
        intro _ l
        have p : (base S).Adj x y := SimpleGraph.mem_edgeFinset.mp h
        exact Sym2.eq_iff.mpr (same_endpoints p.ne l)
  intro q i
  obtain ⟨x,y,d,rfl⟩ := a q i
  exact ⟨s(x,y), SimpleGraph.mem_edgeFinset.mpr (show (base S).Adj x y from ⟨d,i⟩),rfl⟩

theorem minimal_size [Nonempty V] (a : Only S) (h : MinimalGenerating S) :
    #S + 1 = Fintype.card V := by
  rw [← size a]
  exact ((tree a).mp h).card_edgeFinset

theorem parts_iff (a : Only S) : (network a).Bipartite ↔ 1 < Fintype.card V := by
  rw [Fintype.one_lt_card_iff_nontrivial]
  constructor
  · rintro ⟨p,h,_⟩
    have t := h.nontrivial
    obtain ⟨f,g,d⟩ := exists_pair_ne (Perm V)
    by_contra! l
    exact d (Perm.ext fun _ => Subsingleton.elim _ _)
  intro h
  exact bipartite a

theorem parts (a : Only S) (h : S.Nonempty) : (network a).Bipartite := by
  obtain ⟨g,i⟩ := h
  obtain ⟨x,y,d,_⟩ := a _ i
  have : Nontrivial V := ⟨x,y,d⟩
  exact bipartite a

end Swaps

end Cayley

end
end Xu
