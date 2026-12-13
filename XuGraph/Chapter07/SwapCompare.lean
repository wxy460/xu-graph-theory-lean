import XuGraph.Chapter07.SwapFamilies
import XuGraph.Chapter07.SwapTable
import XuGraph.Chapter07.CayleySix

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

theorem distinguish (a : Only S) (b : Only T) :
    (network a).Adj = (network b).Adj ↔ S = T := by
  constructor
  · intro h
    ext p
    simpa only [adjacent,inv_one,one_mul] using
      (show (network a).Adj 1 p ↔ (network b).Adj 1 p by rw [h])
  intro e
  subst T
  rfl

theorem fromGraph_iso [Fintype V] (G H : SimpleGraph V) :
    (fromGraph G).Isomorphic (fromGraph H) ↔ Nonempty (G ≃g H) := by
  rw [fromGraph,fromGraph,← isomorphism,recover,recover]

theorem different_three : (star 3).Adj ≠ (bubble 3).Adj := by
  intro h
  have d := (distinguish (just (splitGraph 3 1)) (just (SimpleGraph.pathGraph 3))).mp h
  have i : swap (0 : Fin 3) 2 ∈ bubbleSet 3 := by
    rw [bubbleSet,← d,star_pair]
    decide
  rw [bubble_pair] at i
  exact (by decide : ¬ ((0 : Fin 3).val+1 = (2 : Fin 3).val ∨
    (2 : Fin 3).val+1 = (0 : Fin 3).val)) i

theorem same_three : (star 3).Isomorphic (bubble 3) := by
  rw [star,bubble,fromGraph_iso]
  refine ⟨swap 0 1,fun {x y} => ?_⟩
  change (SimpleGraph.pathGraph 3).Adj (swap 0 1 x) (swap 0 1 y) ↔
    (x.val < 1 ∧ 1 ≤ y.val) ∨ (y.val < 1 ∧ 1 ≤ x.val)
  rw [SimpleGraph.pathGraph_adj]
  revert x y
  decide +kernel

theorem star_bubble_different (h : 4 ≤ n) :
    ¬(star n).Isomorphic (bubble n) := by
  rw [star,bubble,fromGraph_iso]
  rintro ⟨p⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  have t (i : Fin n) (j : 1 ≤ i.val) :
      (p a).val+1 = (p i).val ∨ (p i).val+1 = (p a).val :=
    SimpleGraph.pathGraph_adj.mp (p.map_adj_iff.mpr (.inl ⟨Nat.zero_lt_one,j⟩))
  have l := t b le_rfl
  have m := t c (by show 1 ≤ 2; decide)
  have r := t d (by show 1 ≤ 3; decide)
  have u : p b ≠ p c := p.injective.ne fun e => absurd (congrArg Fin.val e) (by decide : (1:ℕ) ≠ 2)
  have v : p b ≠ p d := p.injective.ne fun e => absurd (congrArg Fin.val e) (by decide : (1:ℕ) ≠ 3)
  have w : p c ≠ p d := p.injective.ne fun e => absurd (congrArg Fin.val e) (by decide : (2:ℕ) ≠ 3)
  omega

end Swaps

end Cayley

end
end Xu
