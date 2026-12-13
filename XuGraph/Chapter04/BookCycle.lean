import XuGraph.Chapter04.CostInstances
import XuGraph.Chapter04.CycleSigns

namespace Xu
open FlowTable
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace FlowTable
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ)

theorem negative_certificate {f g : Fin m → ℕ} {x : Fin (n+2)}
    (p : T.graph.paired.DirectedWalk x x) (u : 0 < p.length) (v : T.graph.SignedPath p)
    (h : T.Valid f) {s : ℕ} (pos : 0 < s) (a : Marking.amount T.limit f p.edges = s)
    (d : lineCost b p.edges < 0) (z : ∀ i, Marking.revise T.limit f p.edges i = g i) :
    (T.priced b).AugmentingCycle (lift f) p ∧ (T.priced b).room (lift f) p u = s ∧
    (T.priced b).Cancel (lift g) (lift f) ∧ (T.priced b).cancelFull (lift f) p u = lift g := by
  have t := (T.cycle_amount b h p u).symm.trans (congrArg Nat.cast a)
  have r := ((T.priced b).augmenting_iff (f := lift f) u v).mpr (t.ge.trans_lt' (Nat.cast_pos.mpr pos))
  have k : (T.priced b).charge p < 0 := by rw [← T.line_cost]; exact_mod_cast d
  have e := (T.cycle_revision b h r).symm.trans (congrArg lift (funext z))
  exact ⟨r,t,⟨x,p,r,k,e.symm⟩,e⟩

end FlowTable

namespace Figure419
open Figure41 (f flow S)
abbrev C := T.priced b

def p : T.graph.paired.DirectedWalk 3 3 :=
  .cons (y := 5) (7,true) rfl <| .cons (y := 7) (10,false) rfl <|
  .cons (y := 6) (11,true) rfl <| .cons (8,true) rfl (.nil _)

theorem pattern : p.edges = cycle ∧ T.graph.SignedPath p ∧
    cycle.map (T.slack f) = [1,1,2,1] ∧ lineCost b cycle = -6 := by
  refine ⟨rfl,?_,by decide +kernel⟩
  unfold DGraph.SignedPath
  decide +kernel

theorem cancellation :
    C.AugmentingCycle flow p ∧ C.room flow p (by decide) = 1 ∧
    C.Cancel (lift g) flow ∧ C.cancelFull flow p (by decide) = lift g := by
  simpa only [Nat.cast_one] using T.negative_certificate b (g := g) p (by decide) pattern.2.1
    Figure41.valid (s := 1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem change :
    C.net.value flow = 8 ∧ C.net.value (lift g) = 8 ∧ C.charge p = -6 ∧
    C.cost flow = 62 ∧ C.cost (lift g) = 56 := by
  have l := Figure41.optimum.2.2.1
  refine ⟨l,(C.same_value Figure41.optimum.1.1 cancellation.2.2.1).2.trans l,?_,?_,?_⟩
  · rw [← T.line_cost b p,pattern.1,pattern.2.2.2]
    norm_num
  · rw [T.expense_eq b f,show expense b f = 62 by decide +kernel]; norm_num
  rw [T.expense_eq,show expense b g = 56 by decide +kernel]; norm_num

def π : Fin 8 → ℤ := ![0,2,5,8,6,7,6,8]

theorem best : C.Optimal (lift g) ∧ C.Negative flow ∧ ¬ C.Negative (lift g) := by
  have t : C.Cheapest (lift g) := T.cheapest b g (by decide +kernel) π (by decide +kernel)
  exact ⟨⟨C.still_maximum Figure41.optimum.1 cancellation.2.2.1,t⟩,
    C.profitable_iff.mp (C.cancel_iff.mp ⟨_,cancellation.2.2.1⟩),
    (C.cheapest_iff_no_negative t.1).mp t⟩

def other : Fin 12 → ℕ := ![6,2,0,3,3,0,2,0,0,3,3,2]

theorem not_unique : C.Optimal (lift other) ∧ C.Optimal (lift g) ∧ lift other ≠ lift g := by
  have o := T.optimum b other (k := 8) (by decide +kernel) π (by decide +kernel) Figure41.side
    (by decide +kernel) (by decide +kernel)
  refine ⟨o.1,best.1,fun h => ?_⟩
  have u := congrFun h 5
  exact (by decide : other 5 ≠ g 5) (Nat.cast_injective (R := ℝ) u)

end Figure419
end Xu
