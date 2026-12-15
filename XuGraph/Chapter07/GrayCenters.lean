import XuGraph.Chapter07.GrayRowCycle

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Subgroup
variable {K : Type} [Group K] {a₁ a₂ c : K}

theorem Spins.in_center (w : Spins a₁ a₂) (i : a₁*c = c*a₁) (j : a₂*c = c*a₂) :
    c ∈ center K :=
  mem_center_iff.mpr fun z => mem_centralizer_singleton_iff.mp
    (w.generates (centralizer {c}) (mem_centralizer_singleton_iff.mpr i)
      (mem_centralizer_singleton_iff.mpr j) z)

theorem Spins.comm (w : Spins a₁ a₂) (e : a₁*a₂ = a₂*a₁) (u v : K) : u*v = v*u := by
  have l := w.in_center rfl e.symm
  have r := w.in_center e rfl
  exact mem_center_iff.mp (w.generates (center K) l r v) u

theorem map_central (σ : MulAut K) (j : c ∈ center K) : σ c ∈ center K := by
  apply mem_center_iff.mpr
  intro x
  obtain ⟨a,rfl⟩ := σ.surjective x
  rw [← map_mul,← map_mul,mem_center_iff.mp j]

theorem Spins.rotate_square (w : Spins a₁ a₂) (j : a₂^2 ∈ center K) :
    a₁^2 ∈ center K := by
  obtain ⟨σ,_,l⟩ := w.cycle
  have t := map_central σ j
  rw [map_pow,l,inv_pow] at t
  exact inv_mem_iff.mp t

theorem small_index {U : Subgroup K} (h : U.index ≤ 2) (x : K) [Finite K] :
    x^2 ∈ U := by
  have n : U.index ≠ 0 := index_ne_zero_of_finite
  rcases (show U.index = 1 ∨ U.index = 2 by omega) with r|r
  · rw [index_eq_one.mp r];trivial
  haveI := normal_of_index_eq_two r
  exact r ▸ U.pow_index_mem x

theorem low_index [Finite K] (U : Subgroup K) (t : Nat.card K ≤ 2 * Nat.card U) :
    U.index ≤ 2 := by
  rw [← U.index_mul_card] at t
  exact Nat.le_of_mul_le_mul_right t Nat.card_pos

theorem power_sizes (s : n ∣ 16) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
  obtain ⟨k,m,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 4)).mp s
  interval_cases k <;> decide

theorem center_le_four [Finite K] (s : Nat.card K ∣ 16) (n : a₁*a₂ ≠ a₂*a₁) :
    Nat.card (center K) ≤ 4 := by
  by_contra! r
  have i := power_sizes ((card_subgroup_dvd_card (center K)).trans s)
  have w := low_index (center K) (by have := Nat.le_of_dvd (by decide : 0 < 16) s;omega)
  have p : (center K).index ≠ 0 := index_ne_zero_of_finite
  rcases (show (center K).index = 1 ∨ (center K).index = 2 by omega) with b|b
  · have f : a₂ ∈ center K := by rw [index_eq_one.mp b];trivial
    exact n (mem_center_iff.mp f _)
  rw [index_eq_card] at b
  haveI := isCyclic_of_prime_card b
  exact n (commutative_of_cyclic_center_quotient (QuotientGroup.mk' (center K))
    (QuotientGroup.ker_mk' _).le a₁ a₂)

theorem Spins.square [Finite K] (w : Spins a₁ a₂) (s : Nat.card K ∣ 16)
    (n : a₁*a₂ ≠ a₂*a₁) : a₁^2 ∈ center K := by
  haveI : Nontrivial K := ⟨_,_,n⟩
  obtain ⟨m,_,r⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 4)).mp s
  haveI := (IsPGroup.of_card r).center_nontrivial
  let C := centralizer ({a₁} : Set K)
  by_cases i : Nat.card C ≤ 4
  · let U := (center K).subgroupOf C
    have j : Nat.card U = Nat.card (center K) :=
      Nat.card_congr (subgroupOfEquivOfLe (show center K ≤ C from center_le_centralizer _)).toEquiv
    have l : 1 < Nat.card (center K) := Finite.one_lt_card
    have x : a₁ ∈ C := mem_centralizer_singleton_iff.mpr rfl
    exact mem_subgroupOf.mp (small_index (low_index U (by omega)) (⟨a₁,x⟩ : C))
  have l := power_sizes (C.card_subgroup_dvd_card.trans s)
  have z := Nat.le_of_dvd (by decide : 0 < 16) s
  have f := small_index (low_index C (by omega)) a₂
  exact w.rotate_square (w.in_center (mem_centralizer_singleton_iff.mp f).symm
    ((Commute.refl a₂).pow_right 2).eq)

end Flags.Cubic

end
end Xu
