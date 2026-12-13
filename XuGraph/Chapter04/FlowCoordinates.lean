import XuGraph.Chapter04.CostCriterion
import XuGraph.Chapter02.VectorCoordinates

namespace Xu
open Finset Matrix
variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V] {f g : E → ℝ}

namespace CapacityNetwork
variable (N : CapacityNetwork V E)

def returning : DGraph V (Option E) :=
  ⟨N.graph.vertices,fun e => e.elim (N.sink,N.source) N.graph.ends⟩

noncomputable def circulation (f : E → ℝ) (e : Option E) : ℝ :=
  e.elim (N.value f) f

theorem return_cycle (a : N.Flow f) : N.returning.CycleVector (N.circulation f) := by
  intro v
  rw [← sub_eq_zero,← DGraph.divergence_at,DGraph.divergence,Fintype.sum_option]
  change (if N.sink = v then N.value f else 0) - (if N.source = v then N.value f else 0) +
    N.net f v = 0
  by_cases h : N.source = v
  · subst v; simp [N.distinct.symm,value]
  by_cases i : N.sink = v
  · subst v; simp [N.distinct,N.balance f a]
  simp [h,i,a.2 v (Ne.symm h) (Ne.symm i)]

theorem difference_cycle (a : N.Flow f) (b : N.Flow g) (eq : N.value g = N.value f) :
    N.graph.CycleVector (g - f) := by
  intro v
  rw [← sub_eq_zero,← DGraph.divergence_at,DGraph.divergence_incidence,mulVec_sub,Pi.sub_apply,
    ← DGraph.divergence_incidence,← DGraph.divergence_incidence,sub_eq_zero]
  change N.net g v = N.net f v
  by_cases h : v = N.source
  · subst v;exact eq
  by_cases k : v = N.sink
  · subst v;exact neg_injective ((N.balance g b).symm.trans (eq.trans (N.balance f a)))
  rw [a.2 v h k,b.2 v h k]

variable [DecidableEq E] {T : Finset E}

theorem difference_expansion (h : N.graph.underlying.SpanningForest T)
    (a : N.Flow f) (b : N.Flow g) (eq : N.value g = N.value f) :
    g = f + (fun j : ↥(Tᶜ : Finset E) => g j.val - f j.val) ᵥ* N.graph.cycleMatrix h := by
  have t := N.graph.cycle_expansion h (N.difference_cycle a b eq)
  change (fun j : ↥(Tᶜ : Finset E) => g j.val - f j.val) ᵥ* N.graph.cycleMatrix h = _ at t
  rw [t,add_sub_cancel]

end CapacityNetwork

namespace CostNetwork
variable [DecidableEq E] (C : CostNetwork V E) {T : Finset E}
  (h : C.net.graph.underlying.SpanningForest T)

noncomputable def term (f g : E → ℝ) (j : ↥(Tᶜ : Finset E)) :=
  (g j.val - f j.val) * ((C.net.graph.cycleMatrix h).row j ⬝ᵥ C.price)

theorem sum_terms (a : C.net.Flow f) (b : C.net.Flow g) (eq : C.net.value g = C.net.value f) :
    ∑ j, C.term h f g j = C.cost g - C.cost f := by
  change (fun j : ↥(Tᶜ : Finset E) => (g - f) j.val) ⬝ᵥ
    ((C.net.graph.cycleMatrix h) *ᵥ C.price) = _
  rw [dotProduct_mulVec,C.net.graph.cycle_expansion h (C.net.difference_cycle a b eq),sub_dotProduct]
  rfl

theorem sum_nonneg (a : C.net.Flow f) (b : C.net.Flow g) (eq : C.net.value g = C.net.value f)
    (l : ∀ ⦃x⦄ (p : C.walk x x), C.AugmentingCycle f p → 0 ≤ C.charge p) :
    0 ≤ ∑ j, C.term h f g j := by
  rw [C.sum_terms h a b eq]
  exact sub_nonneg.mpr (((C.cheapest_iff_cycles a).mpr l).2 g b eq)

end CostNetwork
end Xu
