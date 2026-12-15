import XuGraph.Chapter07.HSNeighbors

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

section
variable {A : Type*} [Group A] (ρ : A →* Perm V)
  (inj : Function.Injective ρ) (exact_range : ρ.range = simple)

include exact_range in
theorem stable_image (N : Subgroup A) (h : N.Normal) : Stable (N.map ρ) := by
  intro p hp q hq
  rw [← exact_range] at hp
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,t,rfl⟩ := hq
  exact ⟨_,h.conj_mem y t x,by simp⟩

include inj exact_range in
theorem size : Nat.card A = 44352000 := by
  rw [← even_order,← exact_range]
  exact Nat.card_congr (Equiv.ofInjective ρ inj)

include inj exact_range in
theorem index_not_eleven (N : Subgroup A) (h : N.Normal) (n : N ≠ ⊥) :
    ¬ 11 ∣ N.index := by
  have m : N.map ρ ≤ simple := by rw [← exact_range];exact fun _ ⟨x,_,e⟩ => ⟨x,e⟩
  have b : N.map ρ ≠ ⊥ := fun e => n (Subgroup.map_injective inj (e.trans (Subgroup.map_bot ρ).symm))
  have d := multiple_eleven (stable_image ρ exact_range N h) m b
  rw [Subgroup.card_map_of_injective inj] at d
  intro f
  have a := Nat.mul_dvd_mul d f
  rw [Subgroup.card_mul_index,size ρ inj exact_range] at a
  exact (by decide : ¬ 11 * 11 ∣ 44352000) a

theorem eleven_mem (N : Subgroup A) [N.Normal] (h : ¬ 11 ∣ N.index)
    {x : A} (m : x^11 = 1) : x ∈ N := by
  let q := QuotientGroup.mk' N
  have d := orderOf_dvd_of_pow_eq_one ((map_pow q x 11).symm.trans
    ((congrArg q m).trans (map_one q)))
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp d with b|b
  · exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp b)
  apply False.elim
  apply h
  rw [N.index_eq_card,← b]
  exact orderOf_dvd_natCard (q x)

include inj exact_range in
theorem simplicity [Finite A] : IsSimpleGroup A := by
  letI : Fintype A := Fintype.ofFinite _
  letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card,size ρ inj exact_range];decide)
  constructor
  intro N h
  by_cases n : N = ⊥
  · exact Or.inl n
  have k := index_not_eleven ρ inj exact_range N h n
  have b : Contains (N.map ρ) := by
    apply from_eleven
    intro p t w
    have u := eleven_even w t
    rw [← exact_range] at u
    obtain ⟨x,rfl⟩ := u
    refine ⟨x,eleven_mem N k ?_,rfl⟩
    apply inj
    rw [map_pow,w,map_one]
  right
  apply N.eq_top_of_le_card
  rw [size ρ inj exact_range,← Subgroup.card_map_of_injective (K := N) inj]
  exact lower b

end

theorem simple_group : IsSimpleGroup simple :=
  simplicity simple.subtype simple.subtype_injective (Subgroup.range_subtype _)

theorem higman_sims : IsSimpleGroup even := by
  apply simplicity (group.subtype.comp even.subtype)
    (group.subtype_injective.comp even.subtype_injective)
  rw [MonoidHom.range_comp,Subgroup.range_subtype]
  rfl

theorem not_simple : ¬ IsSimpleGroup group := by
  intro h
  have k := h.eq_bot_or_eq_top_of_normal even (by unfold even;infer_instance)
  have v := even_size
  rcases k with e|e
  · rw [e] at v
    simp at v
  rw [e,Subgroup.card_top,full_order] at v
  contradiction

theorem noncommuting :
    gen 0 ∈ simple ∧ gen 1 ∈ simple ∧ gen 0 * gen 1 ≠ gen 1 * gen 0 := by
  refine ⟨contains 0 (by decide),contains 1 (by decide),fun h => ?_⟩
  have e := DFunLike.congr_fun h 0
  exact (by decide +kernel : applyTo 0 (applyTo 1 0) ≠ applyTo 1 (applyTo 0 0)) e

end HigmanSims

end
end Xu
