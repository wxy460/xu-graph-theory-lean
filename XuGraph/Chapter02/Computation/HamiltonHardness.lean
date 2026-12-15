import XuGraph.Chapter02.Computation.PackedHamilton
import XuGraph.Chapter02.Computation.TourReduction

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}
namespace Lanes
open Xu.Decision


theorem link_time {L : Literals A} {i j : A → ℕ} (a : Num Γ Γ.size) (q : Query Γ L)
    (n : Num Γ u) (m : Num Γ v) (r : Num Γ i) (s : Num Γ j) :
    Test Γ (fun z => linkAt (arcAt (u z) (v z) (L z)) (i z) (j z)) := by
  have x := r.div (.const 4)
  have y := s.div (.const 4)
  have h := r.mod (.const 4)
  have k := s.mod (.const 4)
  exact ((x.equal y).and (h.succ.equal k)).or
    ((h.equal (.const 3)).and ((k.equal (.const 0)).and (arc_time a q n m x y)))

theorem satGraph_time : Efficient satGraph := by
  intro A Γ u v L z n m q
  have d := (total_num n m).mul (.const 4)
  apply d.gridOf d (R := fun x => edgeAt (arcAt (u x) (v x) (L x)))
  intro B Δ r e i j hi hj _ _
  have a := (z.up e).eq (fun y => (e.size y).symm)
  have t : Query Δ (fun y => L (r y)) := q.pull e
  exact (link_time a t (n.up e) (m.up e) hi hj).or (link_time a t (n.up e) (m.up e) hj hi)

theorem sat_to_hamilton : Reduces cnfLanguage hamiltonLanguage :=
  satGraph_time.reduction empty_no_graph satGraph_iff

theorem hamilton_complete : HamiltonNPComplete :=
  ⟨hamilton_np,hard_by_sat sat_to_hamilton⟩

theorem salesman_complete : SalesmanNPComplete := salesman_of_hamilton hamilton_complete

theorem one_two_complete : NPComplete oneTwoLanguage := restricted_complete hamilton_complete

theorem approximation {A : TourAlgorithm} {k : ℕ} (run : WithinFactor k A)
    (time : Complexity.P (testLength k A)) : ∀ B, NP B ↔ Complexity.P B :=
  factor_implies_p_np hamilton_complete run time

end Lanes

end

end Xu.Complexity.Stack
