import XuGraph.Chapter07.Lexicographic
import XuGraph.Chapter07.CayleyRepresentation

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace LexProduct

open Cayley
variable {A B : Type*} [Group A] [Group B] {R : V → V → Prop} {T : W → W → Prop}

def steps (S : Generators A) (U : Generators B) : Generators (A × B) where
  carrier := {z | z.1 = 1 ∧ z.2 ∈ U.carrier ∨ z.1 ∈ S.carrier}
  nonempty := by
    obtain ⟨a,s⟩ := S.nonempty
    exact ⟨(a,1),.inr s⟩
  excludes := by
    rintro (⟨_,h⟩|h)
    · exact U.excludes h
    exact S.excludes h

theorem inverse_steps (S : Generators A) (U : Generators B)
    (s : ∀ x ∈ S.carrier, x⁻¹ ∈ S.carrier)
    (t : ∀ y ∈ U.carrier, y⁻¹ ∈ U.carrier) :
    ∀ z ∈ (steps S U).carrier, z⁻¹ ∈ (steps S U).carrier := by
  rintro ⟨a,b⟩ (⟨p,h⟩|h)
  · change a = 1 at p
    subst a
    exact .inl ⟨inv_one,t b h⟩
  exact .inr (s a h)

def relation (R : V → V → Prop) (T : W → W → Prop) (p q : V × W) :=
  (p.1 = q.1 ∧ T p.2 q.2) ∨ R p.1 q.1

def model (f : Model R A) (g : Model T B) : Model (relation R T) (A × B) where
  steps := steps f.steps g.steps
  label := f.label.prodCongr g.label
  step p q := by
    change (p.1 = q.1 ∧ T p.2 q.2 ∨ R p.1 q.1) ↔
      (f.label p.1)⁻¹ * f.label q.1 = 1 ∧
      (g.label p.2)⁻¹ * g.label q.2 ∈ g.steps.carrier ∨
      (f.label p.1)⁻¹ * f.label q.1 ∈ f.steps.carrier
    rw [f.step,g.step,inv_mul_eq_one,f.label.injective.eq_iff]

def graphModel (f : Model G.Adj A) (g : Model H.Adj B) :
    Model (graph G H).Adj (A × B) where
  steps := (model f g).steps
  label := (model f g).label
  step p q := (adj G H p q).trans ((model f g).step p q)

theorem problem748b (f : HasModel G.Adj) (g : HasModel H.Adj) :
    HasModel (graph G H).Adj := by
  obtain ⟨A,ga,⟨f⟩⟩ := f
  obtain ⟨B,gb,⟨g⟩⟩ := g
  exact ⟨A × B,inferInstance,⟨graphModel f g⟩⟩

theorem directed (f : HasModel D.Arc) (g : HasModel J.Arc) :
    HasModel (relation D.Arc J.Arc) := by
  obtain ⟨A,ga,⟨f⟩⟩ := f
  obtain ⟨B,gb,⟨g⟩⟩ := g
  exact ⟨A × B,inferInstance,⟨model f g⟩⟩

end LexProduct

end
end Xu
