import XuGraph.Chapter07.OrbitExceptions
import XuGraph.Chapter07.CycleGroup
import XuGraph.Chapter06.EdgeProduct

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

theorem VertexTransitive.cartesian (u : G.VertexTransitive) (v : H.VertexTransitive) :
    (G.cartesian H).VertexTransitive := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  obtain ⟨p,i⟩ := u x y
  obtain ⟨q,j⟩ := v a b
  refine ⟨⟨Equiv.prodCongr p.val q.val,fun m l => ?_⟩,Prod.ext i j⟩
  rw [cartesian_adj,cartesian_adj]
  exact or_congr (and_congr (p.property _ _) q.val.injective.eq_iff.symm)
    (and_congr p.val.injective.eq_iff.symm (q.property _ _))

theorem cycle_symmetric (n : ℕ) : (cycleGraph (n+2)).SymmetricGraph := by
  refine ⟨fun x y => ⟨Prism.rotate (y-x),sub_add_cancel _ _⟩,fun x y => ⟨Prism.rotate (y-x),?_⟩⟩
  change s(y-x+x,y-x+(x+1)) = s(y,y+1)
  rw [← add_assoc,sub_add_cancel]

theorem six_cycle :
    (cycleGraph 5).Bipartite ∧ (cycleGraph 5).SymmetricGraph ∧ (cycleGraph 5).Regular 2 := by
  refine ⟨⟨fun i => decide (Even i.val),?_,?_⟩,cycle_symmetric 3,?_⟩
  · unfold Function.Surjective;decide +kernel
  · unfold Adj;decide +kernel
  unfold Regular
  decide +kernel

def dyad : UGraph Bool Unit := ⟨inferInstance,fun _ => s(false,true)⟩

theorem dyad_complete : dyad.Complete := by
  unfold Complete Simple Loop Function.Injective Adj
  decide +kernel

def prism711 := (cycleGraph 2).cartesian dyad

theorem prism_rule (u v : Fin 3 × Bool) :
    prism711.Adj u v ↔ (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by
  revert u v
  unfold Adj
  decide +kernel

theorem figure711_left :
    prism711.Simple ∧ prism711.VertexTransitive ∧ ¬prism711.EdgeTransitive := by
  refine ⟨(Wheel.simple_rim 0).cartesian dyad_complete.1,
    VertexTransitive.cartesian (cycle_symmetric 0).1 (complete_transitive dyad_complete).1,?_⟩
  intro t
  have a : prism711.Adj (0,false) (1,false) := (prism_rule _ _).mpr (by decide)
  have b : prism711.Adj (0,false) (0,true) := (prism_rule _ _).mpr (by decide)
  obtain ⟨p,k⟩ := t.map_pair a b
  have l := (p.property (0,false) (2,false)).mp ((prism_rule _ _).mpr (by decide))
  have r := (p.property (1,false) (2,false)).mp ((prism_rule _ _).mpr (by decide))
  have no (z) : ¬(prism711.Adj (0,false) z ∧ prism711.Adj (0,true) z) := by
    rw [prism_rule,prism_rule]
    cases z with
    | mk x y => cases y <;> simp
  rcases k with ⟨i,j⟩ | ⟨i,j⟩ <;> rw [i] at l <;> rw [j] at r
  · exact no _ ⟨l,r⟩
  exact no _ ⟨r,l⟩

end UGraph

end
end Xu
