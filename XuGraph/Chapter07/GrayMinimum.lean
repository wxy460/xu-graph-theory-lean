import XuGraph.Chapter07.GrayStopCyclic
import XuGraph.Chapter07.GrayStopFive
import XuGraph.Chapter07.GrayStopPlane
import XuGraph.Chapter07.GrayTestPlaneC
import XuGraph.Chapter07.GrayTestGrid1
import XuGraph.Chapter07.GrayTestGrid2
import XuGraph.Chapter07.GrayTestGrid4

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

theorem cyclic_elimination (α : K ≃* Phase 9) : RejectNine K :=
  ⟨Wiring.Excluded.pull wires0_sound α reject0_9,
   Wiring.Excluded.pull wires1_sound α reject1_9,
   Wiring.Excluded.pull wires2_sound α reject2_9,
   Wiring.Excluded.pull wires3_sound α reject3_9,
   Wiring.Excluded.pull wires4_sound α reject4_9,
   Wiring.Excluded.pull wires5_sound α reject5_9,
   Wiring.Excluded.pull wires6_sound α reject6_9,
   Wiring.Excluded.pull wires7_sound α reject7_9⟩

theorem plane_elimination (α : K ≃* Plane) : RejectNine K :=
  ⟨Wiring.Excluded.pull wires0_sound α reject0_33,
   Wiring.Excluded.pull wires1_sound α reject1_33,
   Wiring.Excluded.pull wires2_sound α reject2_33,
   Wiring.Excluded.pull wires3_sound α reject3_33,
   Wiring.Excluded.pull wires4_sound α reject4_33,
   Wiring.Excluded.pull wires5_sound α reject5_33,
   Wiring.Excluded.pull wires6_sound α reject6_33,
   Wiring.Excluded.pull wires7_sound α reject7_33⟩

theorem prime_elimination (α : K ≃* Phase 5) : RejectFive K :=
  ⟨Wiring.Excluded.pull wires8_sound α reject8_5,
   Wiring.Excluded.pull wires9_sound α reject9_5,
   Wiring.Excluded.pull wires10_sound α reject10_5,
   Wiring.Excluded.pull wires11_sound α reject11_5,
   Wiring.Excluded.pull wires12_sound α reject12_5,
   Wiring.Excluded.pull wires13_sound α reject13_5⟩

theorem reject_nine (K : Type) [Group K] [Finite K] (c : Nat.card K = 9) : RejectNine K := by
  rcases order_nine c with a|a
  · exact cyclic_elimination (Classical.choice a).symm
  exact plane_elimination (Classical.choice a).symm

theorem reject_five (K : Type) [Group K] [Finite K] (c : Nat.card K = 5) : RejectFive K := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a⟩ := cyclic_phase (isCyclic_of_prime_card c) c
  exact prime_elimination a.symm

theorem Board.minimum [Finite V] [Finite W] (h : Board R) : 27 ≤ Nat.card V :=
  h.by_wires reject_nine reject_five

theorem component_minimum [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple)
    (r : G.Regular 3) (t : G.Semisymmetric) (x : V) : 54 ≤ Nat.card (Part G.Adj x) := by
  have h := of_semisymmetric s r t
  rw [h.parts x]
  exact Nat.mul_le_mul_left 2 (h.board x).minimum

theorem minimum : Gray.Minimum := by
  intro V E _ _ _ G s r t
  haveI : Nonempty V := by
    by_contra! k
    exact t.2.2 (fun x => isEmptyElim x)
  let x := Classical.arbitrary V
  have w : Nat.card (Part G.Adj x) ≤ Nat.card V :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := V)] at w
  exact (component_minimum s r t x).trans w

theorem attained : Gray.Minimum ∧ Gray.graph.order = 54 ∧ Gray.graph.Simple ∧
    Gray.graph.Connected ∧ Gray.graph.Regular 3 ∧ Gray.graph.Semisymmetric :=
  ⟨minimum,Gray.figure712_right⟩

end Flags.Cubic

end
end Xu
