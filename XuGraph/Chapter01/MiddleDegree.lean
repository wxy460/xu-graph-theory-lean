import XuGraph.Chapter01.SelfComplement

namespace Xu
open Finset SimpleGraph
variable {V : Type*} [Fintype V]

theorem middle_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (simpleRelation G).SelfComplementary) (hn : Fintype.card V % 4 = 1) :
    Odd #{x | G.degree x = (Fintype.card V - 1) / 2} := by
  classical
  obtain ⟨p, hp⟩ := h
  let e : G ≃g Gᶜ := ⟨p, fun {x y} => (hp x y).symm⟩
  let m := (Fintype.card V - 1) / 2
  have pair (x : V) : G.degree (p x) + G.degree x = 2 * m := by
    have eq : Gᶜ.degree (p x) = G.degree x := e.degree_eq x
    rw [G.degree_compl] at eq
    have := G.degree_lt_card_verts (p x)
    unfold m
    omega
  have counts : #{x | G.degree x < m} = #{x | m < G.degree x} := by
    apply card_equiv p
    intro x
    simp only [mem_filter, mem_univ, true_and]
    have := pair x
    omega
  have split (x : V) :
      (if G.degree x < m then 1 else 0) + (if G.degree x = m then 1 else 0) +
      (if m < G.degree x then 1 else 0) = 1 := by
    split_ifs <;> omega
  have sum := sum_congr (s₁ := univ) rfl (fun x _ => split x)
  rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter,
    counts, sum_const, card_univ, smul_eq_mul, mul_one] at sum
  change Odd #{x | G.degree x = m}
  rw [Nat.odd_iff]
  omega

end Xu
