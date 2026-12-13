import XuGraph.Chapter05.TourGap

namespace Xu.Salesman

variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W} {i j x : V}
    {l : List V} [AddCommMonoid W] [LinearOrder W]

theorem original_cycle (k : Represents G w d) (a : BestTour d x l)
    {p : G.Walk x x} (h : p.HamiltonCycle) (e : p.interior = l) :
    BestCycle w p ∧ p.pathWeight w = via d x l x := by
  subst l
  exact ⟨k.best_cycle h a,k.cost _ h.1.1⟩

variable [IsOrderedCancelAddMonoid W]

theorem complete_closure (c : G.Complete) (k : Represents G w d) (m : Distances d) :
    Closure G w d := by
  refine ⟨fun i j => ?_,fun p => m.walk_bound (fun e a b h => (k e a b h).ge) p⟩
  by_cases h : i = j
  · subst j
    exact ⟨.nil i,(m.self i).symm⟩
  obtain ⟨e,t⟩ := c.2 i j h
  exact ⟨.cons e t (.nil j),by simpa [Chain.pathWeight,Chain.edges] using k e i j t⟩

theorem optimal_on_original [Fintype V] (n : 3 ≤ Fintype.card V)
    (k : Represents G w d) (m : Closure G w d) (a : BestTour d x l)
    (b : Admissible G x l) :
    ∃ p : G.Walk x x, BestCycle w p ∧ BestRoute w p ∧ p.pathWeight w = via d x l x := by
  classical
  obtain ⟨p,h,e⟩ := list_cycle (G := G) n a.1 b
  obtain ⟨u,f⟩ := original_cycle k a h e
  refine ⟨p,u,⟨h.2,fun z q t => ?_⟩,f⟩
  suffices pos : ∀ e, 0 ≤ w e by
    obtain ⟨s,v⟩ := m.from_route pos q t
    exact f.trans_le ((a.2 _ _ s).trans v)
  intro e
  obtain ⟨⟨i,j⟩,r⟩ := Sym2.mk_surjective (G.ends e)
  obtain ⟨q,b⟩ := m.attain i i
  have z₃ := m.lower (Chain.cons (R := G.step) (x := i) (y := j) e r.symm
    (.cons e (r.symm.trans (Sym2.eq_swap ..)) q))
  rw [Chain.weight_cons,Chain.weight_cons,b,← add_assoc] at z₃
  by_contra! v
  exact (add_lt_of_neg_left _ (add_neg v v)).not_ge z₃

theorem lower_route (m : Closure G w d) (pos : ∀ e, 0 ≤ w e)
    (h : BestTour d x l) {p : G.Walk i i} (u : Route p) :
    via d x l x ≤ p.pathWeight w := by
  classical
  obtain ⟨s,b⟩ := m.from_route pos p u
  exact (h.2 _ _ s).trans b

theorem negative_edge {e : E} (t : G.ends e = s(i,j)) (h : w e < 0) :
    ¬ ∃ a, Problem G w a := by
  rintro ⟨a,x,p,b,_⟩
  obtain ⟨u,v,rfl⟩ := p.split_vertex (b.1 i)
  let q : G.Walk i i := .cons e t (.cons e (t.trans (Sym2.eq_swap ..)) (.nil i))
  have neg : q.pathWeight w < 0 := by
    simpa [q,Chain.pathWeight,Chain.edges] using add_neg h h
  have z : Route (u.append (q.append v)) := by
    intro y
    have m := b.1 y
    rw [Chain.mem_append] at m ⊢
    exact m.imp_right fun r => (Chain.mem_append ..).mpr (.inr r)
  have l := b.2 x _ z
  rw [append_cost,append_cost,append_cost] at l
  exact (add_lt_add_right (add_lt_of_neg_left _ neg) _).not_ge l

theorem small_no_cycle [Fintype V] (s : G.Simple) (n : Fintype.card V < 3) :
    ¬ G.Hamiltonian := by
  rintro ⟨x,p,h⟩
  exact n.not_ge ((G.simple_cycle_lower s p h.1).trans_eq h.length_eq)

end Xu.Salesman
