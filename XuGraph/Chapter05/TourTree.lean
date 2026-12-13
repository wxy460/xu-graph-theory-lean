import XuGraph.Chapter05.SalesmanCycle
import XuGraph.Chapter02.MinimumTrees
import XuGraph.Chapter02.RootedDistances

namespace Xu.Salesman
open Finset

variable {V E W : Type*} {G : UGraph V E} {w : E → W} {d : V → V → W}
    {x y : V} {T : Finset E} {l : List V}

theorem connected_complete (c : G.Complete) : G.Connected := by
  intro x y
  by_cases h : x = y
  · exact h ▸ Relation.ReflTransGen.refl
  exact .single (c.2 _ _ h)

theorem walk_tree [Fintype V] [DecidableEq E] (p : G.Walk x y) (s : p.Simple)
    (cover : ∀ v, v ∈ p.vertices) : G.SpanningTree p.edges.toFinset := by
  refine G.small_span ?_ ?_
  · obtain ⟨q,h,_⟩ := G.restrict_edges (F := p.edges.toFinset) p
      fun _ m => List.mem_toFinset.mpr m
    let K := G.onEdges p.edges.toFinset
    have all (v) : K.related.r x v := q.reach_mem (by rw [h];exact cover v)
    exact fun u v => K.related.trans (K.related.symm (all u)) (all v)
  rw [List.toFinset_card_of_nodup (p.simple_path (ends := G.ends) (fun _ _ _ a => a) s).1]
  exact (p.span_length s cover).le

theorem remove_arc [Fintype V] [AddCommMonoid W] {p : G.Walk x x} (h : p.HamiltonCycle)
    (w : E → W) : ∃ e S, G.SpanningTree S ∧ e ∉ S ∧ p.pathWeight w = w e + S.sum w := by
  classical
  cases p with
  | nil => exact (Nat.lt_irrefl _ h.1.1).elim
  | cons e a q =>
    have u : q.Simple := h.1.2.1
    have m (v) : v ∈ q.vertices := by
      rcases List.mem_cons.mp (h.2 v) with rfl|b
      · exact q.end_mem
      exact b
    obtain ⟨k,t⟩ := List.nodup_cons.mp h.1.2.2
    exact ⟨e,_,walk_tree q u m,fun z => k (List.mem_toFinset.mp z),
      by rw [Chain.weight_cons,List.sum_toFinset w t];rfl⟩

variable [AddCommMonoid W] [LinearOrder W]

theorem minimum_exists [Fintype E] (c : G.Complete) (w : E → W) : ∃ T, G.MinimumTree w T :=
  (G.minimum_iff w).mpr (connected_complete c)

omit [LinearOrder W] in
theorem tour_tree [Fintype V] (n : 3 ≤ Fintype.card V) (c : G.Complete)
    (k : Represents G w d) (u : Visits x l) :
    ∃ e S, G.SpanningTree S ∧ e ∉ S ∧ via d x l x = w e + S.sum w := by
  obtain ⟨p,h,rfl⟩ := complete_cycle n c u
  rw [← k.cost p h.1.1]
  exact remove_arc h w

variable [IsOrderedCancelAddMonoid W]

theorem mst_le_tour [Fintype V] (n : 3 ≤ Fintype.card V) (c : G.Complete)
    (k : Represents G w d) (m : G.MinimumTree w T) (pos : ∀ e, 0 ≤ w e) (u : Visits x l) :
    T.sum w ≤ via d x l x := by
  obtain ⟨e,S,h,_,a⟩ := tour_tree n c k u
  exact (m.2 S h).trans ((le_add_of_nonneg_left (pos e)).trans_eq a.symm)

theorem mst_lt_tour [Fintype V] (n : 3 ≤ Fintype.card V) (c : G.Complete)
    (k : Represents G w d) (m : G.MinimumTree w T) (pos : ∀ e, 0 < w e) (u : Visits x l) :
    T.sum w < via d x l x := by
  obtain ⟨e,S,h,_,a⟩ := tour_tree n c k u
  rw [a]
  exact (m.2 S h).trans_lt (lt_add_of_pos_left _ (pos e))

omit [IsOrderedCancelAddMonoid W] in
theorem edge_positive (r : Represents G w d) (s : ∀ e, ¬ G.Loop e)
    (h : ∀ i j, i ≠ j → 0 < d i j) (e : E) : 0 < w e := by
  obtain ⟨⟨i,j⟩,u⟩ := Sym2.mk_surjective (G.ends e)
  change s(i,j) = G.ends e at u
  rw [r e i j u.symm]
  refine h i j ?_
  rintro rfl
  exact s e (by rw [UGraph.Loop,u.symm];simp)

end Xu.Salesman
