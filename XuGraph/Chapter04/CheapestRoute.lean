import XuGraph.Chapter04.TightPrices

namespace Xu.CostNetwork
variable {V E : Type*} (C : CostNetwork V E) {f : E → ℝ} {p : C.net.Route}

def LeastRoute (f : E → ℝ) (p : C.net.Route) :=
  C.net.Incrementing f p ∧ ∀ q : C.net.Route, C.net.Incrementing f q → C.charge p ≤ C.charge q

def Shortest (f : E → ℝ) (p : C.net.Route) :=
  C.net.graph.paired.Allowed (C.available f) p ∧
  ∀ q : C.net.Route, C.net.graph.paired.Allowed (C.available f) q → C.charge p ≤ C.charge q

theorem least_of_shortest (h : C.Shortest f p) (s : C.net.graph.SignedPath p) :
    C.LeastRoute f p := ⟨⟨s,h.1⟩,fun q t => h.2 q t.2⟩

variable [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V]

theorem least_tight (h : C.Cheapest f) (t : C.LeastRoute f p) :
    ∃ π, C.Prices f π ∧ π C.net.sink - π C.net.source = C.charge p :=
  C.net.graph.paired.tight_potential _ _
    (C.net.graph.paired.conservative_of_no_negative _ _ ((C.cheapest_iff_no_negative h.1).mp h))
    p t.1.2 (fun q a s => t.2 q ⟨C.net.graph.signed_simple q s,a⟩)

theorem least_iff_shortest (h : C.Cheapest f) (s : C.net.graph.SignedPath p) :
    C.LeastRoute f p ↔ C.Shortest f p := by
  refine ⟨fun t => ⟨t.1.2,fun q a => ?_⟩,fun t => C.least_of_shortest t s⟩
  obtain ⟨π,i,e⟩ := C.least_tight h t
  rw [← e]
  exact sub_le_iff_le_add'.mpr (C.net.graph.paired.potential_lower _ _ i q a)

theorem shortest_exists (h : C.Cheapest f) (a : C.net.Augmentable f) :
    ∃ p : C.net.Route, p.Simple ∧ C.Shortest f p ∧ C.LeastRoute f p := by
  obtain ⟨q,_,b⟩ := a
  obtain ⟨p,u,v,l⟩ := C.net.graph.paired.least_between _ _
    (C.net.graph.paired.conservative_of_no_negative _ _ ((C.cheapest_iff_no_negative h.1).mp h))
    q b
  exact ⟨p,v,⟨u,l⟩,C.least_of_shortest ⟨u,l⟩ (C.net.graph.signed_simple p v)⟩

theorem revise_least (h : C.Cheapest f) (t : C.LeastRoute f p)
    {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ C.net.bottleneck f p) :
    C.Cheapest (C.revise f p s) ∧ C.net.value (C.revise f p s) = C.net.value f + s := by
  have tr : p.Trail := List.Nodup.of_map _ t.1.1.1
  obtain ⟨u,v⟩ := C.net.augmentation h.1 tr lo
    (fun i a => hi.trans (C.net.bottleneck_le f p i a))
  refine ⟨⟨u,fun g a b => ?_⟩,v⟩
  obtain ⟨π,i,e⟩ := C.least_tight h t
  have k := C.cost_lower h.1 a i
  rw [b,show C.net.value (C.revise f p s) = C.net.value f + s from v,add_sub_cancel_left,
    e,← C.charge_revision (f := f) p tr s] at k
  exact (sub_le_sub_iff_right _).mp k

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem revise_full (f : E → ℝ) (p : C.net.Route) :
    C.revise f p (C.net.bottleneck f p) = C.net.augment f p := by
  ext e
  simp [revise,CapacityNetwork.augment,CapacityNetwork.adjust]

theorem augment_least (h : C.Cheapest f) (t : C.LeastRoute f p) :
    C.Cheapest (C.net.augment f p) := by
  rw [← C.revise_full]
  exact (C.revise_least h t ((C.net.incrementing_iff p).mp t.1).2.le le_rfl).1

end Xu.CostNetwork
