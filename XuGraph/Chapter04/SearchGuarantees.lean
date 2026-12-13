import XuGraph.Chapter04.CostSearch

namespace Xu.FlowTable
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ) {f : Fin m → ℕ}
  {l : List (Fin m × Bool)}

theorem no_negative (h : T.Valid f) :
    T.findNegative b f = none ↔ (T.priced b).Cheapest (lift f) := by
  rw [findNegative,List.find?_eq_none,(T.priced b).cheapest_iff_no_negative (T.valid h).1,
    CostNetwork.Negative,← DGraph.conservative_iff]
  constructor
  · intro k x p a d
    have r := k p.edges ((T.circuits_iff b f h).mpr ⟨x,p,rfl,a,d⟩)
    rw [decide_eq_true_eq,not_lt] at r
    change 0 ≤ (T.priced b).charge p
    rw [← T.line_cost b p]
    exact_mod_cast r
  intro k l m
  obtain ⟨x,p,rfl,a,d⟩ := (T.circuits_iff b f h).mp m
  have r : 0 ≤ (T.priced b).charge p := k p a d
  rw [← T.line_cost b p] at r
  rw [decide_eq_true_eq,not_lt]
  exact_mod_cast r

theorem found_cycle (h : T.Valid f) (a : T.findNegative b f = some l) :
    ∃ x, ∃ p : T.graph.paired.DirectedWalk x x, p.edges = l ∧
      (T.priced b).AugmentingCycle (lift f) p ∧ (T.priced b).charge p < 0 := by
  unfold findNegative at a
  obtain ⟨x,p,rfl,v,d⟩ := (T.circuits_iff b f h).mp (List.mem_of_find?_eq_some a)
  have k := List.find?_some a
  simp only [decide_eq_true_eq] at k
  have r : (T.priced b).charge p < 0 := by rw [← T.line_cost];exact_mod_cast k
  obtain ⟨u,s⟩ := (T.priced b).negative_projects d r
  exact ⟨x,p,rfl,⟨u,s,v⟩,r⟩

theorem no_route (h : T.Valid f) :
    T.byCost b f = none ↔ T.network.Maximum (lift f) := by
  change (T.paths f).argmin (score b n) = none ↔ _
  rw [List.argmin_eq_none,T.network.maximum_iff (T.valid h).1]
  constructor
  · rintro e ⟨q,a⟩
    have m := (T.paths_iff f h).mpr ⟨q,rfl,a⟩
    rw [e] at m
    contradiction
  intro k
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r u
  obtain ⟨p,_,a⟩ := (T.paths_iff f h).mp u
  exact k ⟨p,a⟩

theorem score_bound {q : List (Fin m × Bool)} (u : q.length ≤ n+2)
    (t : score b n l ≤ score b n q) :
    lineCost b l ≤ lineCost b q ∧ (lineCost b l = lineCost b q → l.length ≤ q.length) := by
  unfold score at t
  constructor
  · by_contra! k
    have p : lineCost b q + 1 ≤ lineCost b l := by omega
    have r := mul_le_mul_of_nonneg_right p (by positivity : (0:ℤ) ≤ n+3)
    linarith
  intro k
  rw [k] at t
  omega

theorem found_route (h : T.Valid f) (a : T.byCost b f = some l)
    (v : (T.priced b).Cheapest (lift f)) :
    ∃ p : T.network.Route, p.edges = l ∧ (T.priced b).FirstBest (lift f) p := by
  have u : l ∈ (T.paths f).argmin (score b n) := a
  obtain ⟨p,rfl,s,d⟩ := (T.paths_iff f h).mp (List.argmin_mem u)
  have r (q : T.network.Route) (g : T.network.Augmenting (lift f) q) :
      (T.priced b).charge p ≤ (T.priced b).charge q ∧
        ((T.priced b).charge q = (T.priced b).charge p → p.length ≤ q.length) := by
    have w := List.Nodup.length_le_card g.1
    rw [Chain.length_vertices,Fintype.card_fin] at w
    obtain ⟨e,k⟩ := score_bound b (l := p.edges) (q := q.edges) (Nat.le_of_succ_le w)
      (List.le_of_mem_argmin ((T.paths_iff f h).mpr ⟨q,rfl,g⟩) u)
    rw [← T.line_cost b p,← T.line_cost b q]
    exact ⟨by exact_mod_cast e,fun j => k (by exact_mod_cast j.symm)⟩
  refine ⟨p,rfl,s,⟨d,fun q t => ?_⟩,fun q j t => (r q ⟨j,t⟩).2⟩
  obtain ⟨z,k,w⟩ := (T.priced b).shortest_exists v ⟨p,s,d⟩
  exact (r z ⟨k,w.1.1⟩).1.trans (w.1.2 q t)

end Xu.FlowTable
