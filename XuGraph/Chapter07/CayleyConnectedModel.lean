import XuGraph.Chapter07.CubePortModel
import XuGraph.Chapter07.ReplacementRenaming

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {V W E F B : Type*} [Group B] {G : UGraph V E} {H : UGraph W F}

def Model.relabel {R : V → V → Prop} {L : W → W → Prop}
    (m : Model L B) (e : V ≃ W) (h : ∀ p q, R p q ↔ L (e p) (e q)) : Model R B where
  steps := m.steps
  label := e.trans m.label
  step p q := (h p q).trans (m.step _ _)

theorem Model.connected_iff [Finite B] (m : Model G.Adj B) (T : Finset B)
    (h : (T : Set B) = m.steps.carrier) : G.Connected ↔ Generates T := by
  rw [← strong_iff]
  have edge (x y : V) : G.Adj x y ↔ (digraph T).Arc (m.label x) (m.label y) := by
    rw [m.step,arc,← h]
    rfl
  constructor
  · intro c x y
    obtain ⟨u,rfl⟩ := m.label.surjective x
    obtain ⟨v,rfl⟩ := m.label.surjective y
    exact (c u v).lift m.label fun a b => (edge a b).mp
  intro c x y
  have e : ∀ a b, (digraph T).Arc a b → G.Adj (m.label.symm a) (m.label.symm b) := by
    intro a b
    rw [edge,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact id
  simpa only [Equiv.symm_apply_apply] using
    Relation.ReflTransGen.lift m.label.symm e (c (m.label x) (m.label y))

theorem Model.moves [Fintype B] (m : Model G.Adj B) (h : G.Connected) :
    Generates m.steps.carrier.toFinset :=
  (m.connected_iff _ (Set.coe_toFinset _)).mp h

def Model.renumber {U L : Type*} {K : UGraph U L}
    (P : Replacement.Ports G W) (Q : Replacement.Ports G U)
    (c : H.Complete) (d : K.Complete) (m : Model (Replacement.graph Q K).Adj B) :
    Model (Replacement.graph P H).Adj B := by
  refine m.relabel (Replacement.rename P Q) (fun p q => ?_)
  rw [Replacement.complete_rule P c,Replacement.complete_rule Q d,
    Replacement.same_layer,Replacement.same_layer,(Replacement.rename P Q).injective.ne_iff,
    Replacement.next_rename,(Replacement.rename P Q).injective.eq_iff]

end Cayley

end
end Xu
