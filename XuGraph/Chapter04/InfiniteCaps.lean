import XuGraph.Chapter04.CostAlgorithms

namespace Xu.CostNetwork
open Finset
variable {V E : Type*} [Fintype E] [DecidableEq V] (C : CostNetwork V E)
  (U : Set E) {f : E → ℝ}

def Admissible (g : E → ℝ) :=
  (∀ e, 0 ≤ g e ∧ (e ∉ U → g e ≤ C.net.weight e)) ∧
    ∀ v, v ≠ C.net.source → v ≠ C.net.sink → C.net.net g v = 0

def BestUnbounded (f : E → ℝ) :=
  C.Admissible U f ∧ ∀ g, C.Admissible U g →
    C.net.value g ≤ C.net.value f ∧ (C.net.value g = C.net.value f → C.cost f ≤ C.cost g)

open scoped Classical in
noncomputable def enlarged (g : E → ℝ) : CostNetwork V E where
  net := {
    C.net with
    weight := fun e => if e ∈ U then max (C.net.weight e) (g e) else C.net.weight e
    nonneg := fun e => by split; exacts [(C.net.nonneg e).trans (le_max_left _ _),C.net.nonneg e] }
  price := C.price

theorem optimal_unbounded [Fintype V] (h : C.Optimal f)
    (cut : C.net.Cut) (tight : C.net.capacity cut = C.net.value f)
    (finite : ∀ e ∈ U, ¬ C.net.graph.Leaves cut.side e)
    (free : ∀ e ∈ U, f e < C.net.weight e) : C.BestUnbounded U f := by
  classical
  refine ⟨⟨fun e => ⟨(h.1.1.1 e).1,fun _ => (h.1.1.1 e).2⟩,h.1.1.2⟩,fun g a => ?_⟩
  let H := C.enlarged U g
  have le (e) : C.net.weight e ≤ H.net.weight e := by
    simp only [H,enlarged]
    split <;> simp
  have v : H.net.Flow f :=
    ⟨fun e => ⟨(h.1.1.1 e).1,(h.1.1.1 e).2.trans (le e)⟩,h.1.1.2⟩
  have z : H.net.Flow g := by
    refine ⟨fun e => ⟨(a.1 e).1,?_⟩,a.2⟩
    simp only [H,enlarged]
    split
    · exact le_max_right _ _
    exact (a.1 e).2 ‹_›
  let B : H.net.Cut := ⟨cut.side,cut.start,cut.stop⟩
  have eq : H.net.capacity B = C.net.capacity cut := by
    apply sum_congr rfl
    intro e _
    change (if C.net.graph.Leaves cut.side e then H.net.weight e else 0) = _
    by_cases t : e ∈ U
    · simp [finite e t]
    simp [H,enlarged,t]
  refine ⟨(H.net.weak_duality g z B).trans (eq.trans tight).le,fun r => ?_⟩
  obtain ⟨π,p⟩ := (C.cheapest_iff_prices h.1.1).mp h.2
  have q : H.Prices f π := by
    obtain ⟨j,k⟩ := C.prices_iff.mp p
    refine H.prices_iff.mpr ⟨fun e t => j e ?_,k⟩
    by_cases u : e ∈ U
    · exact free e u
    simpa [H,enlarged,u] using t
  exact (H.cheapest_of_prices v q).2 g z r

end Xu.CostNetwork
