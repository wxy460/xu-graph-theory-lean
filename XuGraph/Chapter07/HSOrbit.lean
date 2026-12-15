import XuGraph.Chapter07.HSGraph
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

abbrev Team := Subgroup (Perm V)

variable {K : Team} {B : List V} {u v w : V} {p : Perm V}

def anchors (K : Team) (B : List V) : Team where
  carrier := {g | g ∈ K ∧ ∀ x ∈ B, g x = x}
  one_mem' := ⟨K.one_mem,fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1,fun x h => by
    rw [Perm.mul_apply,hb.2 x h,ha.2 x h]⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1,fun x h => by
    rw [Perm.inv_eq_iff_eq,ha.2 x h]⟩

theorem anchor : p ∈ anchors K B ↔ p ∈ K ∧ ∀ x ∈ B, p x = x := Iff.rfl

theorem anchored : anchors K B ≤ K := fun _ h => h.1

@[simp] theorem base (K : Team) : anchors K [] = K := by ext g; simp [anchor]

theorem more : anchors K (u :: B) ≤ anchors K B :=
  fun _ h => ⟨h.1,fun x j => h.2 x (List.mem_cons_of_mem _ j)⟩

def orbit (K : Team) (u : V) : Finset V := univ.filter fun v => ∃ g ∈ K, g u = v

theorem member : v ∈ orbit K u ↔ ∃ g ∈ K, g u = v := by simp [orbit]

theorem here (K : Team) (u : V) : u ∈ orbit K u := member.mpr ⟨1,K.one_mem,rfl⟩

theorem extend (a : v ∈ orbit K u) (b : w ∈ orbit K v) : w ∈ orbit K u := by
  obtain ⟨g,h,rfl⟩ := member.mp a
  obtain ⟨f,k,rfl⟩ := member.mp b
  exact member.mpr ⟨f*g,K.mul_mem k h,rfl⟩

theorem step (K : Team) (B : List V) (u : V) :
    (orbit (anchors K B) u).card * Nat.card (anchors K (u :: B)) = Nat.card (anchors K B) := by
  let A := anchors K B
  letI : Fintype (MulAction.orbit A u) := Fintype.ofFinite _
  letI : Fintype (MulAction.stabilizer A u) := Fintype.ofFinite _
  have o : (↑(orbit A u) : Set V) = MulAction.orbit A u := by
    ext v
    rw [mem_coe,member,MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g,h,e⟩ => ⟨⟨g,h⟩,e⟩,fun ⟨g,e⟩ => ⟨g.val,g.property,e⟩⟩
  have st : (anchors K (u :: B)).subgroupOf A = MulAction.stabilizer A u := by
    ext g
    rw [Subgroup.mem_subgroupOf,MulAction.mem_stabilizer_iff]
    constructor
    · exact fun h => h.2 u List.mem_cons_self
    intro e
    exact ⟨g.property.1,fun x t => (List.mem_cons.mp t).elim
      (fun h => h.symm ▸ (show g.val u = u from e)) (g.property.2 x)⟩
  have t := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A u
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← o,← st,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show anchors K (u::B) ≤ A from more)).toEquiv] at t
  change Nat.card ↥(orbit A u) * _ = _ at t
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at t
  exact t

end HigmanSims

end
end Xu
