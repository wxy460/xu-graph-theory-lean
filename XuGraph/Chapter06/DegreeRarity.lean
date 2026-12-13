import XuGraph.Chapter06.DegreeBands

namespace Xu.UGraph
namespace DegreeRace
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {A S T : Finset E}
  {U W : Finset (Finset E)} {a b d n q r t L : ℕ}

variable [Fintype V] {J : V → Finset E}

noncomputable def bad (J : V → Finset E) :=
  univ.filter (fun S => ∃ x, Tied J x S)

theorem split (J : V → Finset E) (b : ℕ) :
    (bad J).card ≤ (∑ x, (atStep J x b 0).card) + ∑ x, (high (J x) b).card := by
  let U := univ.biUnion fun x => atStep J x b 0
  let W := univ.biUnion fun x => high (J x) b
  have sub : bad J ⊆ U ∪ W := by
    intro S m
    obtain ⟨x,h⟩ := (mem_filter.mp m).2
    rcases le_total (level (J x) S) b with p|p
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_univ _,atStep_iff.mpr (start h p)⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_univ _,high_iff.mpr p⟩)
  exact (card_le_card sub).trans ((card_union_le U W).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))

theorem Large.unique (a : Large n L r) (c : ∀ x, (J x).card = n) (s : Thin J) :
    L*(∑ x, (atStep J x (limit n r) 0).card) ≤ 2*Fintype.card (Finset E) := by
  have u : (↑(univ : Finset V) : Set V).PairwiseDisjoint (fun x => bands J x (limit n r) L) :=
    fun _ _ _ _ d => apart s d
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum fun x _ => a.many (c x) s) ?_
  rw [← Finset.mul_sum,← card_biUnion u]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

theorem Large.sum_rare (a : Large n L r) (c : ∀ x, (J x).card = n)
    (h : Fintype.card V = n+1) :
    L*(∑ x, (high (J x) (limit n r)).card) ≤ Fintype.card (Finset E) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [← mul_assoc,mul_comm (n+1) L, Finset.mul_sum]
  refine le_trans (sum_le_sum fun x _ => a.rare (c x)) ?_
  simp [h]

theorem few (a : Large n L r) (c : ∀ x, (J x).card = n) (s : Thin J)
    (h : Fintype.card V = n+1) :
    L*(bad J).card ≤ 3*Fintype.card (Finset E) := by
  have d := Nat.mul_le_mul_left L (split J (limit n r))
  rw [mul_add] at d
  have p := a.unique c s
  have q := a.sum_rare c h
  omega

end DegreeRace

end Xu.UGraph
