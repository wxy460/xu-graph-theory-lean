import XuGraph.Chapter05.TourEuler

namespace Xu.Salesman
open Finset

variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W}
    {x y : V} {T : Finset E} {l : List V}

variable [AddCommMonoid W] [LinearOrder W]

theorem positive_step (d : V → V → W) [IsOrderedCancelAddMonoid W] (x y : V) (l : List V)
    (pos : 0 < via d x l y) :
    0 < d x (l.headD y) ∨ ∃ A a B, l = A ++ a :: B ∧ 0 < d a (B.headD y) := by
  induction l generalizing x with
  | nil => exact Or.inl pos
  | cons a r ih =>
    rw [via] at pos
    by_cases h : 0 < d x a
    · exact Or.inl h
    right
    rcases ih a (lt_of_not_ge fun u => pos.not_ge (add_nonpos (le_of_not_gt h) u)) with b|b
    · exact ⟨[],a,r,rfl,b⟩
    obtain ⟨A,z,B,t,k⟩ := b
    exact ⟨a :: A,z,B,by rw [t,List.cons_append],k⟩

theorem first_bound [Fintype V] (c : G.Complete) (k : Represents G w d)
    (m : G.MinimumTree w T) {y : V} (u : Visits x (y :: l)) : T.sum w ≤ via d y l x := by
  have h : (y :: (l ++ [x])).IsChain G.Adj := by
    have a : (y :: l ++ [x]).Nodup := List.nodup_append_comm.mpr u.1
    exact a.isChain.imp fun i j b => c.2 i j b
  obtain ⟨q,b⟩ := walk_of_list h
  have a : q.Simple := by
    rw [Chain.Simple,b,← List.cons_append]
    exact List.nodup_append_comm.mpr u.1
  have cov (v) : v ∈ q.vertices := by
    rw [b,← List.cons_append]
    exact List.perm_append_comm.mem_iff.mpr (u.2 v)
  have len := q.length_vertices
  rw [b,List.length_cons,List.length_append,List.length_singleton] at len
  have eq : q.interior = l := by rw [Chain.interior,b,List.tail_cons,List.dropLast_concat]
  classical
  refine (m.2 _ (walk_tree q a cov)).trans_eq ?_
  rw [List.sum_toFinset w (q.simple_path (ends := G.ends) (fun _ _ _ a => a) a).1,
    ← eq,← k.cost q (by omega)]
  rfl

variable [IsOrderedCancelAddMonoid W]

theorem mst_lt_of_positive [Fintype V] (n : 2 ≤ Fintype.card V) (c : G.Complete)
    (k : Represents G w d) (m : G.MinimumTree w T) (u : Visits x l)
    (pos : 0 < via d x l x) : T.sum w < via d x l x := by
  have start {z : V} {r : List V} (h : Visits z r) (a : 0 < d z (r.headD z)) :
      T.sum w < via d z r z := by
    cases r with
    | nil =>
      have q := h.length
      simp only [List.length_nil] at q
      omega
    | cons y r =>
      rw [via]
      exact (first_bound c k m h).trans_lt (lt_add_of_pos_left _ a)
  rcases positive_step d x x l pos with h|⟨A,a,B,rfl,b⟩
  · exact start u h
  rw [rotate]
  exact start u.rotate (by cases B <;> exact b)

omit [IsOrderedCancelAddMonoid W] in
theorem weight_nonneg (r : Represents G w d) (m : Distances d) (i : E) : 0 ≤ w i := by
  obtain ⟨⟨a,b⟩,h⟩ := Sym2.mk_surjective (G.ends i)
  exact (m.nonneg a b).trans_eq (r _ _ _ h.symm).symm

theorem double_tree [Fintype V] (dist : Distances d) (r : Represents G w d)
    (t : G.SpanningTree T) (u : BestTour d x l) :
    via d x l x ≤ T.sum w + T.sum w := by
  classical
  obtain ⟨v,p,h⟩ := double_euler (G := G.onEdges T) t.1
  have a := on_represents r T
  have b := merge_represents a a
  obtain ⟨s,z⟩ := shortcut_cost dist (fun e i j w => (b e i j w).ge) p h.2.2
  have cost := merge_cost (G := G.onEdges T) (H := G.onEdges T) h
    (fun e : T => w e.val) (fun e : T => w e.val)
  rw [sum_coe_sort] at cost
  exact (u.2 _ _ s).trans (z.trans_eq cost)

theorem double_tree_cycle [Fintype V] (n : 3 ≤ Fintype.card V) (c : G.Complete)
    (dist : Distances d) (r : Represents G w d) (t : G.MinimumTree w T)
    {p : G.Walk x x} (u : BestCycle w p) :
    p.pathWeight w ≤ T.sum w + T.sum w := by
  rw [r.cost _ u.1.1.1]
  exact double_tree dist r t.1 (r.best_tour n c u)

end Xu.Salesman
