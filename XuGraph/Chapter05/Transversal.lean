import XuGraph.Chapter04.CommonTransversal

namespace Xu.Representatives
open Finset

theorem hall {X : Type*} {m : ℕ} (A : Fin m → Set X) :
    (∃ C, Transversal A C) ↔ ∀ J : Finset (Fin m), (J.card : ℕ∞) ≤ (⋃ j ∈ J, A j).encard := by
  constructor
  · rintro ⟨C,h⟩ J
    have l := necessary h h J univ
    simp only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,overlap] at l
    exact l.trans (Set.encard_le_encard Set.inter_subset_left)
  intro h
  suffices Condition A A from (common_iff.mpr this).imp fun _ t => t.1
  intro I J
  have u := card_union_add_card_inter I J
  have v := card_le_univ (I ∪ J)
  rw [Fintype.card_fin] at v
  have b : I.card + J.card - m ≤ (I ∩ J).card := by omega
  refine le_trans (Nat.cast_le.mpr b) ((h _).trans (Set.encard_le_encard ?_))
  intro x t
  obtain ⟨i,a,c⟩ := Set.mem_iUnion₂.mp t
  exact ⟨Set.mem_iUnion₂.mpr ⟨i,(mem_inter.mp a).1,c⟩,
    Set.mem_iUnion₂.mpr ⟨i,(mem_inter.mp a).2,c⟩⟩

end Xu.Representatives
