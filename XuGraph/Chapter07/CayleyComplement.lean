import XuGraph.Chapter07.CayleyFrattini

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

variable [Finite G] [hp : Fact p.Prime]

theorem proper_order (sz : Nat.card G = p ^ 2) {L : Subgroup G} (a : L ≠ ⊥) (b : L ≠ ⊤) :
    Nat.card L = p := by
  obtain ⟨k,l,h⟩ := (Nat.dvd_prime_pow hp.out).mp (show Nat.card L ∣ p ^ 2 from
    sz ▸ L.card_subgroup_dvd_card)
  have e : k ≠ 0 := fun u => a (card_eq_one.mp (by rw [h,u,pow_zero]))
  have f : k ≠ 2 := fun u => b ((L.card_eq_iff_eq_top).mp (by rw [h,u,sz]))
  rw [h,show k = 1 by omega,pow_one]

theorem complement (sz : Nat.card G = p ^ 2) (c : ¬IsCyclic G) (L : Subgroup G) :
    ∃ K : Subgroup G, Disjoint K L ∧ K ⊔ L = ⊤ := by
  by_cases a : L = ⊥
  · exact ⟨⊤,by simp [a],by simp⟩
  by_cases b : L = ⊤
  · exact ⟨⊥,by simp,by simp [b]⟩
  obtain ⟨g,h⟩ : ∃ g : G, g ∉ L := by
    by_contra! q
    exact b (top_unique fun g _ => q g)
  let K := zpowers g
  have n : K ≠ ⊤ := fun e => c (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,e⟩)
  have k : ¬ K ≤ L := fun t => h (t (mem_zpowers g))
  have r := proper_order sz (show K ≠ ⊥ from fun e => k (by rw [e];exact bot_le)) n
  refine ⟨K,disjoint_iff.mpr ?_,?_⟩
  · by_contra q
    have t : K ⊓ L ≠ ⊤ := fun w => n (top_unique (w ▸ (show K ⊓ L ≤ K from inf_le_left)))
    have i : K ⊓ L = K := eq_of_le_of_card_ge inf_le_left
      (by rw [r,proper_order sz q t])
    exact k (i ▸ (show K ⊓ L ≤ L from inf_le_right))
  by_contra q
  have t : K ⊔ L ≠ ⊥ := fun w => a (bot_unique (w ▸ (show L ≤ K ⊔ L from le_sup_right)))
  have i : L = K ⊔ L := eq_of_le_of_card_ge le_sup_right (by
    rw [proper_order sz t q,proper_order sz a b])
  exact k (by rw [i];exact le_sup_left)

omit [Finite G] in
theorem no_middle {H F A : Subgroup G} (i : H.relIndex F = p)
    (x : H ≤ A) (y : A ≤ F) (z : ¬A ≤ H) : A = F := by
  have t := relIndex_mul_relIndex H A F x y
  rw [i] at t
  rcases (Nat.dvd_prime hp.out).mp (show A.relIndex F ∣ p from
    ⟨_,by rw [← t,mul_comm]⟩) with h|h
  · exact y.antisymm (relIndex_eq_one.mp h)
  rw [h] at t
  exact (z (relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right hp.out.pos
    (t.trans (one_mul p).symm)))).elim

end Cayley.Small

end
end Xu
