import XuGraph.Chapter07.CayleyRepresentation
import XuGraph.Chapter01.Cartesian

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Direct

variable {V W E F : Type*} {R : V → V → Prop} {L : W → W → Prop}

def pair (S : Generators Γ) (T : Generators Λ) : Generators (Γ × Λ) where
  carrier := {u | (u.1 ∈ S.carrier ∧ u.2 = 1) ∨ (u.1 = 1 ∧ u.2 ∈ T.carrier)}
  nonempty := by
    obtain ⟨x,h⟩ := S.nonempty
    exact ⟨(x,1),Or.inl ⟨h,rfl⟩⟩
  excludes := fun h => h.elim (fun a => S.excludes a.1) (fun b => T.excludes b.2)

theorem pair_union (S : Generators Γ) (T : Generators Λ) :
    (pair S T).carrier = (S.carrier ×ˢ ({1} : Set Λ)) ∪ (({1} : Set Γ) ×ˢ T.carrier) := rfl

theorem pair_diff (A : Model R Γ) (B : Model L Λ) (x y : V × W) :
    (R x.1 y.1 ∧ x.2 = y.2 ∨ x.1 = y.1 ∧ L x.2 y.2) ↔
      (A.label x.1,B.label x.2)⁻¹ * (A.label y.1,B.label y.2) ∈ (pair A.steps B.steps).carrier := by
  simp only [A.step,B.step,pair,Set.mem_setOf_eq,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,
    Prod.snd_inv,inv_mul_eq_one,Equiv.apply_eq_iff_eq]

def binary (A : Model R Γ) (B : Model L Λ) :
    Model (fun x y : V × W => R x.1 y.1 ∧ x.2 = y.2 ∨ x.1 = y.1 ∧ L x.2 y.2) (Γ × Λ) where
  label := A.label.prodCongr B.label
  steps := pair A.steps B.steps
  step := pair_diff A B

def directed {D : DGraph V E} {J : DGraph W F} (A : Model D.Arc Γ) (B : Model J.Arc Λ) :
    Model (D.cartesian J).Arc (Γ × Λ) where
  label := A.label.prodCongr B.label
  steps := pair A.steps B.steps
  step x y := (D.cartesian_arc J x y).trans (pair_diff A B x y)

def undirected {G : UGraph V E} {H : UGraph W F} (A : Model G.Adj Γ) (B : Model H.Adj Λ) :
    Model (G.cartesian H).Adj (Γ × Λ) where
  label := A.label.prodCongr B.label
  steps := pair A.steps B.steps
  step x y := (G.cartesian_adj H x y).trans (pair_diff A B x y)

universe u

theorem two {V W : Type u} {D : DGraph V E} {J : DGraph W F}
    (h : HasModel D.Arc) (k : HasModel J.Arc) : HasModel (D.cartesian J).Arc := by
  obtain ⟨P,p,⟨a⟩⟩ := h
  obtain ⟨Q,q,⟨b⟩⟩ := k
  exact ⟨P × Q,_,⟨directed a b⟩⟩

theorem two_undirected {V W : Type u} {G : UGraph V E} {H : UGraph W F}
    (h : HasModel G.Adj) (k : HasModel H.Adj) : HasModel (G.cartesian H).Adj := by
  obtain ⟨P,p,⟨a⟩⟩ := h
  obtain ⟨Q,q,⟨b⟩⟩ := k
  exact ⟨P × Q,_,⟨undirected a b⟩⟩

end Direct

end Cayley

end
end Xu
