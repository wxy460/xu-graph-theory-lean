import XuGraph.Chapter07.HSGenerators
import XuGraph.Chapter07.HSOrbit
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Index

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

abbrev sign := (Perm.sign : Perm V →* ℤˣ).comp group.subtype

def even := sign.ker

def simple : Team := even.map group.subtype

theorem simple_iff {p : Perm V} : p ∈ simple ↔ p ∈ group ∧ Perm.sign p = 1 := by
  constructor
  · rintro ⟨q,h,rfl⟩
    exact ⟨q.property,h⟩
  rintro ⟨a,b⟩
  exact ⟨⟨p,a⟩,b,rfl⟩

theorem even_card : Nat.card simple = Nat.card even :=
  Subgroup.card_map_of_injective group.subtype_injective

theorem involution : gen 9 ^ 2 = 1 := by
  ext x : 1
  rw [sq,Perm.mul_apply,gen_apply,gen_apply,Perm.one_apply]
  revert x
  decide +kernel

theorem odd : Perm.sign (gen 9) = -1 := by
  have h : Fintype.card (Function.fixedPoints (gen 9)) = 30 := by
    change Fintype.card {x // applyTo 9 x = x} = 30
    rw [Fintype.card_subtype]
    decide +kernel
  rw [Perm.sign_of_pow_two_eq_one involution,h,order]
  decide

theorem index_two : even.index = 2 := by
  have onto : Function.Surjective sign := by
    intro y
    rcases Int.units_eq_one_or y with rfl | rfl
    · exact ⟨1,map_one _⟩
    exact ⟨⟨gen 9,aut _⟩,odd⟩
  rw [even,Subgroup.index_ker,MonoidHom.range_eq_top.mpr onto,
    Subgroup.card_top,Nat.card_eq_fintype_card]
  decide

theorem twice : 2 * Nat.card simple = Nat.card group := by
  rw [even_card,← index_two,Subgroup.index_mul_card]

theorem eleven_even {p : Perm V} (h : p^11 = 1) (a : p ∈ group) : p ∈ simple := by
  refine simple_iff.mpr ⟨a,?_⟩
  rcases Int.units_eq_one_or (Perm.sign p) with j|j
  · exact j
  have q := congrArg Perm.sign h
  rw [map_pow,j,map_one] at q
  exact False.elim ((by decide : (-1 : ℤˣ)^11 ≠ 1) q)

set_option maxHeartbeats 4000000 in
theorem powers :
    (gen 8)^11 = 1 ∧ ∀ i : Fin 8, (gen i.castSucc.castSucc * gen 8)^11 = 1 := by
  have a : ∀ x, (applyTo 8)^[11] x = x := by decide +kernel
  have b : ∀ i : Fin 8, ∀ x, (applyTo i.castSucc.castSucc ∘ applyTo 8)^[11] x = x := by
    decide +kernel
  constructor
  · ext x : 1
    rw [Perm.coe_pow]
    exact a x
  intro i
  ext x : 1
  rw [Perm.coe_pow]
  exact b i x

def Contains (K : Team) := ∀ i : Tag, i.val < 8 → gen i ∈ K

theorem from_eleven (K : Team) (h : ∀ p ∈ group, p^11 = 1 → p ∈ K) : Contains K := by
  intro i t
  have a := h (gen 8) (aut _) powers.1
  have b := h (gen i * gen 8) (group.mul_mem (aut _) (aut _)) (powers.2 ⟨i.val,t⟩)
  simpa using K.mul_mem b (K.inv_mem a)

theorem contains : Contains simple := from_eleven _ (fun _ a h => eleven_even h a)

end HigmanSims

end
end Xu
