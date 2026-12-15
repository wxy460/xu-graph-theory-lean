import XuGraph.Chapter07.SharpTranslations
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Factorization.PrimePow

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

namespace Sharp
variable {π : B →* Equiv.Perm V} (s : Sharp π) {a b : B}

variable [Fintype V] [Fintype B]

theorem same_order (x : V) {a b : s.translations} (ha : a ≠ 1) (hb : b ≠ 1) :
    orderOf a = orderOf b := by
  obtain ⟨c,e⟩ := s.conjugate x ha hb
  rw [← Subgroup.orderOf_coe,← Subgroup.orderOf_coe b]
  exact SemiconjBy.orderOf_eq c (by rw [SemiconjBy,← e,inv_mul_cancel_right])

theorem prime_order (x : V) {p : ℕ} [hp : Fact p.Prime] (h : p ∣ Fintype.card V) :
    IsPGroup p s.translations := by
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := s.translations) p
    (by rwa [s.size x])
  have na : a ≠ 1 := fun he => hp.out.ne_one (by rw [← ha,he,orderOf_one])
  rw [IsPGroup.iff_orderOf]
  intro b
  by_cases e : b = 1
  · exact ⟨0,by rw [e,orderOf_one,pow_zero]⟩
  exact ⟨1,by rw [s.same_order x e na,ha,pow_one]⟩

include s in
theorem prime_power (more : 1 < Fintype.card V) : IsPrimePow (Fintype.card V) := by
  obtain ⟨x,_,_⟩ := Fintype.one_lt_card_iff.mp more
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd more.ne'
  letI := Fact.mk hp
  obtain ⟨n,en⟩ := IsPGroup.iff_card.mp (s.prime_order x h)
  rw [s.size x] at en
  apply (isPrimePow_nat_iff _).mpr
  refine ⟨p,n,hp,?_,en.symm⟩
  exact Nat.pos_of_ne_zero fun e => more.ne' (by rw [en,e,pow_zero])

omit [Fintype B] in
theorem necessary (more : 1 < Fintype.card V) (c : HasModel (joined (V := V))) :
    IsPrimePow (Fintype.card V) := by
  by_cases big : 4 ≤ Fintype.card V
  · obtain ⟨K,g,⟨m⟩⟩ := c
    letI : Finite (Dart V) := Finite.of_injective (fun p => (p.base,p.tip))
      (fun _ _ e => Dart.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)
    letI := Fintype.ofFinite (Dart V)
    letI := Fintype.ofEquiv _ (m.label : Dart V ≃ K)
    exact prime_power (π := (projectedGroup big).comp m.act) (project_action big m) more
  rcases (show Fintype.card V = 2 ∨ Fintype.card V = 3 by omega) with h|h
  · rw [h]; exact Nat.prime_two.isPrimePow
  rw [h]; exact Nat.prime_three.isPrimePow

end Sharp

end Double

end Replacement

end
end Xu
