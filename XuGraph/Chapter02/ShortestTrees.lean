import XuGraph.Chapter02.Dijkstra

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [AddCommMonoid W]
  [LinearOrder W] [IsOrderedCancelAddMonoid W]
  (D : DGraph V E) (w : E → W) (es : List E) (r : V)

theorem dijkstra_progress (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) (n : ℕ) :
    let s := D.dijkstra w es r n
    ∃ k, D.Accurate w r k s ∧ (k = n ∨ ∀ a, ¬D.Leaves s.tree.seen a) := by
  induction n with
  | zero => exact ⟨0,D.accurate_start w es r pos,.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,t,l⟩ := ih
    rw [dijkstra]
    cases h : D.shortestPick w es (D.dijkstra w es r n) with
    | none => exact ⟨k,t,Or.inr ((D.shortest_none w es all).mp h)⟩
    | some a =>
      have m := (D.shortest_pick w es all h).1
      exact ⟨k+1,D.accurate_step w es r all pos t h,.inl (congrArg (·+1)
        (l.resolve_right fun b => b a m))⟩

variable [Fintype V]

def shortestRun := D.dijkstra w es r (D.order-1)

def distanceRow (v : V) : WithTop W :=
  let s := D.shortestRun w es r
  if v ∈ s.tree.seen then (s.dist v : WithTop W) else ⊤

theorem shortest_seen (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) (v : V) :
    v ∈ (D.shortestRun w es r).tree.seen ↔ D.Reaches r v := by
  haveI := D.vertices
  have p : 0 < D.order := Fintype.card_pos
  obtain ⟨k,g,b⟩ := D.dijkstra_progress w es r all pos (D.order-1)
  constructor
  · exact fun m => D.reach_of_onEdges (g.1.2.2.2.2 v m)
  intro reach
  rcases b with h|h
  · subst k
    have eq := eq_univ_of_card _ (g.1.1.trans (Nat.sub_add_cancel p))
    rw [shortestRun,eq]
    exact mem_univ _
  by_contra z
  obtain ⟨a,m⟩ := (D.reach_iff_cut _ _).mp reach (D.shortestRun w es r).tree.seen g.1.2.2.1 z
  exact h a m

theorem row_infinite (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) (v : V) :
    D.distanceRow w es r v = ⊤ ↔ ¬ D.Reaches r v := by
  rw [← D.shortest_seen w es r all pos]
  simp [distanceRow]

theorem row_distance (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) (v : V) (d : W) :
    D.distanceRow w es r v = d ↔ D.HasDistance w r v d := by
  obtain ⟨k,g,_⟩ := D.dijkstra_progress w es r all pos (D.order-1)
  by_cases m : v ∈ (D.shortestRun w es r).tree.seen
  · have b := D.accurate_distance w r g v m
    rw [distanceRow,if_pos m,WithTop.coe_eq_coe]
    exact ⟨fun h => h ▸ b,fun t => D.has_distance_unique w b t⟩
  rw [distanceRow,if_neg m]
  refine iff_of_false (WithTop.top_ne_coe) ?_
  rintro ⟨p,_,_⟩
  exact m ((D.shortest_seen w es r all pos v).mpr p.reach)

theorem dijkstra_full (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) :
    (D.shortestRun w es r).tree.seen = univ ↔ ∃ T, D.SpanningOutTree r T := by
  rw [D.spanning_out_iff,eq_univ_iff_forall]
  exact forall_congr' (D.shortest_seen w es r all pos)

theorem dijkstra_tree (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e)
    (full : (D.shortestRun w es r).tree.seen = univ) :
    D.ShortestOutTree w r (D.shortestRun w es r).tree.chosen (D.shortestRun w es r).dist := by
  obtain ⟨k,g,_⟩ := D.dijkstra_progress w es r all pos (D.order-1)
  have eq : k = D.order - 1 := by
    have c := g.1.1
    unfold shortestRun at full
    rw [full,card_univ] at c
    unfold order
    omega
  subst k
  refine ⟨D.rooted_final r g.1,fun v => ?_⟩
  obtain ⟨p,j,_,t,e,b⟩ := g.2.2 v (full.symm ▸ mem_univ _)
  exact ⟨p,⟨p.simple_path D.compatible j,e.symm ▸ b⟩,t,e⟩

theorem dijkstra_correct (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e)
    (reach : ∀ v, D.Reaches r v) :
    D.ShortestOutTree w r (D.shortestRun w es r).tree.chosen (D.shortestRun w es r).dist :=
  D.dijkstra_tree w es r all pos ((D.dijkstra_full w es r all pos).mpr
    ((D.spanning_out_iff r).mpr reach))

end Xu.DGraph
