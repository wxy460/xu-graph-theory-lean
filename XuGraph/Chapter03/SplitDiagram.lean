import XuGraph.Chapter03.SplitKFive

namespace Xu.SplitDiagram
open UGraph

def order : Fin 3 → Fin 4 → Fin 6 :=
  ![![2,3,4,5],![2,4,3,5],![2,5,3,4]]

def edges (i : Fin 3) : Fin 11 → Fin 6 × Fin 6 :=
  ![(0,1),(0,order i 0),(0,order i 1),(1,order i 2),(1,order i 3),
    (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def parts (i : Fin 3) : Fin 3 ⊕ Fin 3 → Fin 6 :=
  Sum.elim ![0,order i 2,order i 3] ![1,order i 0,order i 1]

def belongs (i : Fin 3) (a : Fin 6) : Bool := decide (∃ k, parts i (.inl k) = a)

abbrev G (i : Fin 3) := Grid.graph (edges i)

theorem links : ∀ i a b, a ≠ b → parts i a ≠ parts i b := by decide +kernel

theorem across : ∀ i u v, (G i).Adj (parts i (.inl u)) (parts i (.inr v)) := by
  unfold UGraph.Adj
  decide +kernel

theorem contains (i : Fin 3) :
    ∃ j, (biclique (Fin 3)).Preserves (G i)
      ⟨parts i,fun _ _ h => by_contra fun n => links _ _ _ n h⟩ j := by
  apply preserves_of_adj (biclique_simple _)
  rintro u v ⟨⟨a,b⟩,h⟩
  rcases Sym2.eq_iff.mp (show s(Sum.inl a,Sum.inr b) = s(u,v) from h) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact across i a b
  exact (G i).adj_symm (across i a b)

theorem sides : ∀ i, (Finset.univ.filter fun e =>
    belongs i (edges i e).1 ≠ belongs i (edges i e).2).card = 9 := by decide +kernel

def merge : Fin 6 → Fin 5 := ![0,0,1,2,3,4]

theorem restored : ∀ i, ∀ a b : Fin 5, a ≠ b → ∃ e, e ≠ 0 ∧
    s(merge (edges i e).1,merge (edges i e).2) = s(a,b) := by decide +kernel

end Xu.SplitDiagram
