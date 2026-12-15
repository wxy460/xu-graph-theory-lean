import XuGraph.Chapter07.TwistPorts

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

variable {S : Finset A} {T : Finset B} {x : A} {φ : B →* MulAut A}

def standard (S : Finset A) (n : S.Nonempty) (h : 1 ∉ S) (e : invSet S = S) :
    Model (undirected S h e).Adj A where
  steps := ⟨S,n,h⟩
  label := Equiv.refl A
  step := adj h e

theorem replace [Finite B] (hs : 1 ∉ S) (ht : 1 ∉ T)
    (reach : (S : Set A) = orbit φ x) (size : S.card = Nat.card B)
    (hx : x = x⁻¹) (et : invSet T = T) :
    ∃ (h : 1 ∉ steps φ x T) (e : invSet (steps φ x T) = steps φ x T)
      (P : Replacement.Ports (undirected S hs (orbit_closed reach hx)) B),
      (Replacement.graph P (undirected T ht et)).Isomorphic (undirected (steps φ x T) h e) ∧
      ∀ (a : A) (b : B), Replacement.next P (a,b) = (a * φ b x,b) := by
  have i : x ∈ S := reach.symm.subset (self_mem φ x)
  have u : x ≠ 1 := ne_of_mem_of_not_mem i hs
  let m := standard S ⟨x,i⟩ hs (orbit_closed reach hx)
  have r : m.steps.carrier = orbit φ x := reach
  let f := Equiv.refl B
  have j := unique_index reach size
  have s : (undirected S hs (orbit_closed reach hx)).Simple := UGraph.asGraph_simple _
  refine ⟨excludes_one φ u ht,(closed_iff φ u).mpr ⟨et,hx⟩,(labels m f r j).ports s,
    iso m f r j s (UGraph.asGraph_simple _) hx (adj ht et) _ _,?_⟩
  intro a b
  exact (port_neighbor m f r j s hx _ _ _ _).mpr ⟨rfl,rfl⟩

theorem has_step [Finite B] (g : Generates T) (n : 2 ≤ Nat.card B) : T.Nonempty := by
  by_contra h
  rw [Generates, not_nonempty_iff_eq_empty.mp h, coe_empty, Subgroup.closure_empty] at g
  have r : ∀ b : B, b = 1 := fun b => Subgroup.mem_bot.mp (g.symm ▸ Subgroup.mem_top b)
  letI : Unique B := ⟨⟨1⟩,r⟩
  rw [Nat.card_unique] at n
  omega

theorem theorem747 [Finite A] [Finite B] (hs : 1 ∉ S) (ht : 1 ∉ T)
    (g : Generates S) (k : Generates T) (size : S.card = Nat.card B) (n : 2 ≤ Nat.card B)
    (reach : (S : Set A) = orbit φ x) :
    Generates (steps φ x T) ∧ T.Nonempty ∧
    (invSet T = T → x = x⁻¹ →
      ∃ (e₁ : invSet S = S) (e₂ : invSet T = T)
        (h : 1 ∉ steps φ x T) (e : invSet (steps φ x T) = steps φ x T)
        (P : Replacement.Ports (undirected S hs e₁) B),
        (Replacement.graph P (undirected T ht e₂)).Isomorphic (undirected (steps φ x T) h e) ∧
        (undirected (steps φ x T) h e).Connected ∧
        ∀ (a : A) (b : B), Replacement.next P (a,b) = (a * φ b x,b)) := by
  have p := full_steps g k reach
  refine ⟨p,has_step k n,fun et hx => ?_⟩
  obtain ⟨h,e,P,r,z⟩ := replace hs ht reach size hx et
  letI : Finite (A ⋊[φ] B) := Finite.of_equiv (A × B) equivProd.symm
  exact ⟨_,et,h,e,P,r,(network_connected h e).mpr p,z⟩

end Cayley.Twist

end
end Xu
