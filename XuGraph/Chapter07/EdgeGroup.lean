import XuGraph.Chapter07.ArcExtension
import XuGraph.Chapter07.EdgeAction

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

theorem point_group_laws (R : V → V → Prop) {p q : Equiv.Perm V}
    (a : p ∈ relGroup R) (b : q ∈ relGroup R) :
    (1 : Equiv.Perm V) ∈ relGroup R ∧ p * q ∈ relGroup R ∧ p⁻¹ ∈ relGroup R ∧
    ∀ x, (p*q) x = p (q x) :=
  ⟨(relGroup R).one_mem,(relGroup R).mul_mem a b,(relGroup R).inv_mem a,fun _ => rfl⟩

namespace DGraph
variable {D : DGraph V E}

def edgeAutomorphism (D : DGraph V E) (q : Equiv.Perm E) := D.EdgeIso D q

def edgeGroupMap (s : D.Simple) : D.pointGroup →* edgeGroup s :=
  (edgeAction s).rangeRestrict

theorem edgeGroupMap_laws (s : D.Simple) :
    Function.Surjective (edgeGroupMap s) ∧
    ∀ p q, edgeGroupMap s (p*q) = edgeGroupMap s p * edgeGroupMap s q :=
  ⟨(edgeAction s).rangeRestrict_surjective,map_mul _⟩

theorem edgeGroupMap_ker (s : D.Simple) (p : D.pointGroup) :
    p ∈ (edgeGroupMap s).ker ↔ ∀ x, ¬D.Bare x → p.val x = x := by
  rw [MonoidHom.mem_ker]
  change (edgeAction s).rangeRestrict p = 1 ↔ _
  rw [← map_one (edgeAction s).rangeRestrict,Subtype.ext_iff]
  change edgeAction s p = edgeAction s 1 ↔ _
  rw [edgeAction_eq]
  refine ⟨fun h x b => ?_,fun h i => h _ (fun t => t i rfl)⟩
  unfold Bare at b
  push Not at b
  obtain ⟨i,rfl⟩ := b
  exact h i

end DGraph

def UGraph.edgeAutomorphism (G : UGraph V E) (q : Equiv.Perm E) := G.EdgeIso G q

end
end Xu
