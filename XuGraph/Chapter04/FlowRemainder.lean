import XuGraph.Chapter04.IndexedCuts

namespace Xu
open Finset FlowTable
section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {D : DGraph V E}
    {x y : V} {k : ℕ} {f : E → ℝ}

open scoped Classical in
theorem DGraph.UnitFlow.remainder (h : D.UnitFlow x y k f) (d : x ≠ y) :
    ∃ (L : List (D.DirectedWalk x y)) (g : E → ℝ), L.length = k ∧
      (L.flatMap Chain.edges).Nodup ∧ (∀ p ∈ L, p.Simple) ∧
      (∀ e, f e = g e + if e ∈ L.flatMap Chain.edges then 1 else 0) ∧
      (∀ e, g e = 0 ∨ g e = 1) ∧ ∀ v, D.divergence g v = 0 := by
  obtain ⟨L,g,m,t,a,b,u,w⟩ := h.extract d
  refine ⟨L,g,m,t,a,fun e => ?_,u.binary,fun v => ?_⟩
  · by_cases i : e ∈ L.flatMap Chain.edges
    · simp [w,i,b _ i]
    simp [w,i]
  rcases eq_or_ne v x with rfl|i
  · simpa using u.start
  rcases eq_or_ne v y with rfl|j
  · simpa using u.stop d
  exact u.middle v i j

theorem FlowTable.unit_flow {n m : ℕ} (T : FlowTable n m) {a : Fin m → ℕ}
    (h : T.Valid a) (o : ∀ i, T.limit i = 1) (z : T.sent a 0 = k + T.received a 0) :
    T.graph.UnitFlow 0 (sink n) k (lift a) := by
  refine ⟨fun i => ?_,?_,fun v u w => (T.valid h).1.2 v u w⟩
  · have l := h.1 i
    rw [o] at l
    unfold lift
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with t|t <;> simp [t]
  change T.network.net (lift a) 0 = _
  rw [T.net_lift,z,Nat.cast_add,add_sub_cancel_right]

end

namespace ExtraLoop

def network : FlowTable 1 3 where
  ends := ![(0,2),(1,1),(1,0)]
  limit := fun _ => 1
  connected := by
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide

def a : Fin 3 → ℕ := ![1,1,0]

abbrev D := network.graph

theorem unit : D.UnitFlow 0 2 1 (lift a) :=
  network.unit_flow (a := a) (k := 1) (by decide) (fun _ => rfl) (by decide)

theorem maximum : network.network.Maximum (lift a) := by
  have h := network.solution (f := a) (S := {0}) (k := 1)
    (by decide) (by decide) (by decide) (by decide)
  exact h.1

theorem avoids {u v} (p : D.DirectedWalk u v) (i : u ≠ 1) : (1 : Fin 3) ∉ p.edges := by
  induction p with
  | nil => simp [Chain.edges]
  | @cons u w v e r p ih =>
    have t : ∀ j, D.tail j ≠ 1 → j ≠ 1 ∧ D.head j ≠ 1 := by decide
    have s := t e (by rw [DGraph.tail,r];exact i)
    rw [DGraph.head,r] at s
    exact fun j => (List.mem_cons.mp j).elim (Ne.symm s.1) (ih s.2)

theorem uncovered :
    lift a 1 = 1 ∧ ∀ p : D.DirectedWalk 0 2, (1 : Fin 3) ∉ p.edges :=
  ⟨Nat.cast_one,fun p => avoids p (by decide)⟩

end ExtraLoop
end Xu
