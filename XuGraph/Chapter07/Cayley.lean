import XuGraph.Chapter01.Relations
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Equiv.Basic

namespace Xu

variable {Γ : Type*} [Group Γ]

structure Generators (Γ : Type*) [Group Γ] where
  carrier : Set Γ
  nonempty : carrier.Nonempty
  excludes : 1 ∉ carrier

def cayley (S : Generators Γ) : LooplessRel Γ where
  adj x y := x⁻¹ * y ∈ S.carrier
  irrefl x := by simpa using S.excludes

theorem cayley_left (S : Generators Γ) (g : Γ) :
    (cayley S).IsIso (cayley S) (Equiv.mulLeft g) := by
  intro x y
  simp [cayley, mul_assoc]

theorem cayley_transitive (S : Generators Γ) : (cayley S).VertexTransitive := by
  intro x y
  exact ⟨Equiv.mulLeft (y * x⁻¹), cayley_left S _, by simp⟩

theorem cayley_symmetric (S : Generators Γ) (closed : ∀ s ∈ S.carrier, s⁻¹ ∈ S.carrier) :
    Symmetric (cayley S).adj := by
  intro x y h
  simpa [cayley] using closed (x⁻¹ * y) h

end Xu
