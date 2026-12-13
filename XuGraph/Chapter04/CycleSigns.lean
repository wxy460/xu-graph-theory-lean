import XuGraph.Chapter04.CostCriterion

namespace Xu.CostNetwork
variable {V E : Type*} (C : CostNetwork V E) {x : V} {f : E → ℝ} {p : C.walk x x}

theorem slack (e : E) :
    C.net.residual f (e,false) = C.net.weight e - f e ∧
    C.net.residual f (e,true) = f e := ⟨rfl,rfl⟩

theorem double (e : E) :
    C.available f (e,false) ∧ C.available f (e,true) ↔ 0 < f e ∧ f e < C.net.weight e := by
  change 0 < C.net.weight e - f e ∧ 0 < f e ↔ _
  rw [sub_pos,and_comm]

variable [DecidableEq E]

open scoped Classical in
theorem revise_cases (a : C.net.graph.SignedPath p) (s : ℝ) (e : E) :
    C.revise f p s e =
      if e ∈ C.net.forward p then f e + s
      else if e ∈ C.net.backward p then f e - s else f e := by
  rw [C.directions]
  by_cases i : (e,false) ∈ p.edges
  · simp [CapacityNetwork.forward,i,C.net.graph.signed_once a e i]
  by_cases j : (e,true) ∈ p.edges <;>
    simp [CapacityNetwork.forward,CapacityNetwork.backward,i,j]

noncomputable def cancelFull (f : E → ℝ) (p : C.walk x x) (a : 0 < p.length) :=
  C.revise f p (C.room f p a)

variable [Fintype E]

theorem cost_change (h : C.AugmentingCycle f p) :
    C.cost (C.cancelFull f p h.1) ≤ C.cost f ↔ C.charge p ≤ 0 := by
  have pos := (C.augmenting_iff h.1 h.2.1).mp h
  rw [cancelFull,← sub_nonpos,C.charge_revision p (List.Nodup.of_map _ h.2.1.1)]
  exact ⟨fun u => le_of_not_gt (fun l => u.not_gt (mul_pos pos l)),
    mul_nonpos_of_nonneg_of_nonpos pos.le⟩

variable [Fintype V] [DecidableEq V]

theorem forward_term (a : C.Cheapest f) (h : C.AugmentingCycle f p)
    {α : ℝ} (u : 0 ≤ α) : 0 ≤ α * C.charge p :=
  mul_nonneg u ((C.cheapest_iff_cycles a.1).mp a p h)

theorem reverse_term (a : C.Cheapest f) (h : C.AugmentingCycle f p)
    {α : ℝ} (u : α ≤ 0) {b : ℝ} (e : C.charge p = -b) : b ≤ 0 ∧ 0 ≤ α * b := by
  have t : b ≤ 0 := neg_nonneg.mp (e ▸ (C.cheapest_iff_cycles a.1).mp a p h)
  exact ⟨t,mul_nonneg_of_nonpos_of_nonpos u t⟩

end Xu.CostNetwork
