import XuGraph.Chapter06.AutomorphismSum
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

section

variable (H : Type*) {X : Type*} [Group H] [MulAction H X]

abbrev Orbits (H X : Type*) [Group H] [MulAction H X] :=
  Quotient (MulAction.orbitRel H X)

def key (x : X) : Orbits H X := Quotient.mk _ x

theorem related (x y : X) : key H x = key H y ↔ ∃ h : H, h • y = x :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

variable [Fintype H] [Fintype X]

noncomputable def images (B : Finset X) := B.image (key H)

omit [Fintype X] in
theorem lower_images (B : Finset X) :
    B.card ≤ (images H B).card * Fintype.card H := by
  rw [← card_univ,← card_product]
  refine card_le_card_of_surjOn (fun t : Orbits H X × H => t.2 • t.1.out) ?_
  intro x i
  obtain ⟨g,u⟩ := (related H x (key H x).out).mp (Quotient.out_eq _).symm
  exact ⟨(key H x,g),mem_product.mpr ⟨mem_image_of_mem _ i,mem_univ g⟩,u⟩

noncomputable def countOrbits (H X : Type*) [Group H] [MulAction H X] [Fintype X] :=
  Nat.card (Orbits H X)

omit [Fintype H] in
theorem upper_images (B : Finset X) : (images H B).card ≤ countOrbits H X := by
  letI : Fintype (Orbits H X) := Fintype.ofFinite _
  unfold countOrbits
  rw [Nat.card_eq_fintype_card]
  exact card_le_univ _

theorem lower_orbits (X : Type*) [MulAction H X] [Fintype X] : Fintype.card X ≤ countOrbits H X * Fintype.card H :=
  (card_univ (α := X)).ge.trans ((lower_images H univ).trans
    (Nat.mul_le_mul_right _ (upper_images H univ)))

variable [DecidableEq H]

theorem upper_orbits (f : H → ℕ) (b : ∀ h : H, h ≠ 1 →
    Nat.card (MulAction.fixedBy X h) ≤ f h) :
    countOrbits H X * Fintype.card H ≤ Fintype.card X + ∑ h ∈ univ.erase 1, f h := by
  letI : Fintype (Orbits H X) := Fintype.ofFinite _
  letI (h : H) : Fintype (MulAction.fixedBy X h) := Fintype.ofFinite _
  rw [countOrbits,Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
    ← add_sum_erase _ _ (mem_univ 1)]
  refine Nat.add_le_add (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ?_
  refine sum_le_sum fun h i => ?_
  rw [← Nat.card_eq_fintype_card]
  exact b h (mem_erase.mp i).1

end

end DegreeRace

end Xu.UGraph
