import XuGraph.Chapter05.SalesmanRoute

namespace Xu.Salesman

variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W}
  {x y z : V} {l : List V}

def Represents (G : UGraph V E) (w : E → W) (d : V → V → W) :=
  ∀ e a b, G.ends e = s(a,b) → w e = d a b

theorem cycle_visits {p : G.Walk x x} (h : p.HamiltonCycle) : Visits x p.interior := by
  refine ⟨?_,(covers_iff p).mp h.2⟩
  have t := h.1.2.1
  rw [p.last_of_tail h.1.1,List.nodup_append_comm] at t
  exact t

theorem walk_of_list (h : (x :: (l ++ [y])).IsChain G.Adj) :
    ∃ p : G.Walk x y, p.vertices = x :: (l ++ [y]) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨e,a⟩ := (List.isChain_cons_cons.mp h).1
    exact ⟨.cons e a (.nil _),rfl⟩
  | cons z r ih =>
    obtain ⟨⟨e,a⟩,u⟩ := List.isChain_cons_cons.mp h
    obtain ⟨q,k⟩ := ih u
    exact ⟨q.cons e a,congrArg (x :: ·) k⟩

theorem list_cycle [Fintype V] (n : 3 ≤ Fintype.card V) (u : Visits x l)
    (h : (x :: (l ++ [x])).IsChain G.Adj) :
    ∃ p : G.Walk x x, p.HamiltonCycle ∧ p.interior = l := by
  obtain ⟨p,a⟩ := walk_of_list h
  have len := p.length_vertices
  rw [a,List.length_cons,List.length_append,List.length_singleton,u.length] at len
  have eq : p.interior = l := by rw [Chain.interior,a,List.tail_cons,List.dropLast_concat]
  refine ⟨p,⟨p.reduced_cycle (ends := G.ends) (fun _ _ _ v => v) ?_ (by omega) (by omega),
    (covers_iff p).mpr (eq.symm ▸ u.2)⟩,eq⟩
  rw [a,List.tail_cons,List.nodup_append_comm]
  exact u.1

theorem adjacent [Fintype V] (n : 2 ≤ Fintype.card V) (c : G.Complete)
    (u : Visits x l) : (x :: (l ++ [x])).IsChain G.Adj := by
  have a : (x :: l).IsChain G.Adj :=
    u.1.isChain.imp fun i j t => c.2 _ _ t
  have b : (l ++ [x]).IsChain G.Adj := by
    have m : (l ++ [x]).Nodup := List.nodup_append_comm.mpr u.1
    exact m.isChain.imp fun i j t => c.2 _ _ t
  cases l with
  | nil =>
    have e := u.length
    simp only [List.length_nil] at e
    omega
  | cons z l => exact .cons_cons (List.isChain_cons_cons.mp a).1 b

theorem complete_cycle [Fintype V] (n : 3 ≤ Fintype.card V) (c : G.Complete)
    (u : Visits x l) : ∃ p : G.Walk x x, p.HamiltonCycle ∧ p.interior = l :=
  list_cycle n u (adjacent (by omega) c u)

variable [AddCommMonoid W]

theorem Represents.cost (k : Represents G w d) (p : G.Walk x y) (pos : 0 < p.length) :
    p.pathWeight w = via d x p.interior y := by
  induction p with
  | nil => exact (Nat.lt_irrefl 0 pos).elim
  | @cons a b c e t q ih =>
    have eq : (q.cons e t).interior = q.vertices.dropLast := rfl
    rw [eq,Chain.weight_cons,k _ _ _ t]
    cases q with
    | nil => simp [Chain.pathWeight,Chain.edges,Chain.vertices,via]
    | cons f m r =>
      have u : 0 < (Chain.cons (R := G.step) (x := b) f m r).length := Nat.succ_pos _
      rw [ih u,Chain.first_of_drop _ u,via]

variable [LinearOrder W]

theorem Represents.best_cycle (k : Represents G w d) {p : G.Walk x x} (h : p.HamiltonCycle)
    (t : BestTour d x p.interior) : BestCycle w p := by
  refine ⟨h,fun _ q b => ?_⟩
  rw [k.cost _ h.1.1,k.cost _ b.1.1]
  exact t.2 _ _ (cycle_visits b)

theorem Represents.best_tour [Fintype V] (k : Represents G w d) (n : 3 ≤ Fintype.card V)
    (c : G.Complete) {p : G.Walk x x} (h : BestCycle w p) :
    BestTour d x p.interior := by
  refine ⟨cycle_visits h.1,fun i r t => ?_⟩
  obtain ⟨q,u,rfl⟩ := complete_cycle n c t
  rw [← k.cost p h.1.1.1,← k.cost q u.1.1]
  exact h.2 _ q u

abbrev Pair (V : Type*) := (⊤ : SimpleGraph V).edgeSet

abbrev full (V : Type*) [Nonempty V] := UGraph.asGraph (⊤ : SimpleGraph V)

theorem full_complete (V : Type*) [Nonempty V] : (full V).Complete :=
  ⟨UGraph.asGraph_simple _,fun _ _ h => (UGraph.asGraph_adj _ _ _).mpr
    ((SimpleGraph.top_adj _ _).mpr h)⟩

def Distances.edgeWeight (m : Distances d) (e : Pair V) :=
  Sym2.lift ⟨d,m.symm⟩ e.val

theorem Distances.represents [Nonempty V] (m : Distances d) :
    Represents (full V) m.edgeWeight d := by
  intro e a b t
  change e.val = s(a,b) at t
  rw [edgeWeight,t,Sym2.lift_mk]

variable [IsOrderedCancelAddMonoid W]

theorem Closure.cycle_equivalence [Fintype V] [Nonempty V] (m : Closure G w d)
    (pos : ∀ e, 0 ≤ w e) (n : 3 ≤ Fintype.card V) (a : W) :
    Problem G w a ↔ ∃ x, ∃ p : (full V).Walk x x, BestCycle (m.distances pos).edgeWeight p ∧
      p.pathWeight (m.distances pos).edgeWeight = a := by
  have k := (m.distances pos).represents
  rw [m.optimum_iff pos]
  constructor
  · rintro ⟨x,l,h,rfl⟩
    obtain ⟨p,b,rfl⟩ := complete_cycle n (full_complete V) h.1
    exact ⟨x,p,k.best_cycle b h,k.cost _ b.1.1⟩
  rintro ⟨x,p,h,rfl⟩
  exact ⟨x,_,k.best_tour n (full_complete V) h,(k.cost p h.1.1.1).symm⟩

theorem Closure.expand_cycle [Nonempty V] (m : Closure G w d) (pos : ∀ e, 0 ≤ w e)
    {p : (full V).Walk x x} (b : p.HamiltonCycle) :
    ∃ q : G.Walk x x, Route q ∧ q.pathWeight w = p.pathWeight (m.distances pos).edgeWeight := by
  rw [(m.distances pos).represents.cost p b.1.1]
  exact m.to_route (cycle_visits b)

theorem Closure.compress_route [Fintype V] [Nonempty V] (m : Closure G w d) (pos : ∀ e, 0 ≤ w e)
    (n : 3 ≤ Fintype.card V) {p : G.Walk x x} (h : BestRoute w p) :
    ∃ q : (full V).Walk x x, BestCycle (m.distances pos).edgeWeight q ∧
      q.pathWeight (m.distances pos).edgeWeight = p.pathWeight w := by
  classical
  obtain ⟨a,b⟩ := m.best_of_route pos h
  obtain ⟨q,v,t⟩ := complete_cycle n (full_complete V) a.1
  have k := (m.distances pos).represents
  rw [← t] at a b
  exact ⟨q,k.best_cycle v a,(k.cost _ v.1.1).trans b⟩

end Xu.Salesman
