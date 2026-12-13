import XuGraph.Chapter07.CayleyRegular
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

variable [MulAction G V] {x : V}

def Full (A : Type*) [Group A] [MulAction A V] (x : V) := ∀ y, ∃ g : A, g • x = y

def Minimal (A : Type*) [Group A] [MulAction A V] (x : V) :=
  ∀ K : Subgroup A, Full K x → K = ⊤

def Invariant (A : Type*) [Group A] [MulAction A V] (R : V → V → Prop) :=
  ∀ (g : A) x y, R x y ↔ R (g • x) (g • y)

theorem full_iff : Full G x ↔ orbit G x = Set.univ :=
  ⟨fun h => Set.eq_univ_of_forall h,fun t y => (show y ∈ orbit G x by rw [t];trivial)⟩

theorem Full.change (h : Full G x) (y : V) : Full G y := by
  obtain ⟨g,rfl⟩ := h y
  intro z
  obtain ⟨a,rfl⟩ := h z
  exact ⟨a * g⁻¹,by rw [mul_smul,inv_smul_smul]⟩

theorem Full.index (t : Full G x) : (stabilizer G x).index = Nat.card V := by
  rw [index_stabilizer,full_iff.mp t,Set.ncard_univ]

theorem Full.sylow [Finite G] [Fact p.Prime] (t : Full G x)
    (P : Sylow p G) (h : p ^ d ∣ Nat.card V) :
    p ^ d ∣ (stabilizer P x).index := by
  let H := stabilizer G x
  let K := P.toSubgroup
  have a : H.index ∣ (H ⊓ K).index := index_dvd_of_le inf_le_left
  have b : H.index = Nat.card V := t.index
  rw [b,← relIndex_mul_index (show H ⊓ K ≤ K from inf_le_right),inf_relIndex_right] at a
  have e : (p ^ d).Coprime K.index := ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr
    P.not_dvd_index).pow_left _
  exact e.dvd_of_dvd_mul_right (h.trans a)

theorem Full.sylow_full [Finite V] [Finite G] [Fact p.Prime] (t : Full G x)
    (P : Sylow p G) (h : Nat.card V = p ^ d) : Full P x := by
  have a := t.sylow P (dvd_of_eq h.symm)
  rw [index_stabilizer,← h] at a
  apply full_iff.mpr
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [Set.ncard_univ]
  exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩) a

theorem Full.minimal [Finite G] (t : Full G x) :
    ∃ K : Subgroup G, Full K x ∧ Minimal K x := by
  obtain ⟨K,h,m⟩ := exists_minimalFor_of_wellFoundedLT (fun K : Subgroup G => Full K x)
    (fun K => Nat.card K) ⟨⊤,by
      intro y
      obtain ⟨g,a⟩ := t y
      exact ⟨⟨g,trivial⟩,a⟩⟩
  refine ⟨K,h,?_⟩
  intro L e
  have b : Full (L.map K.subtype) x := by
    intro y
    obtain ⟨g,r⟩ := e y
    exact ⟨⟨g.val.val,g.val,g.property,rfl⟩,r⟩
  have i := Nat.card_congr (L.equivMapOfInjective K.subtype K.subtype_injective).toEquiv
  have l := Nat.card_le_card_of_injective L.subtype L.subtype_injective
  dsimp only at m
  have a := m b (i ▸ l)
  rw [← i] at a
  exact Subgroup.eq_top_of_card_eq L (Nat.le_antisymm l a)

end Cayley.Small

end
end Xu
