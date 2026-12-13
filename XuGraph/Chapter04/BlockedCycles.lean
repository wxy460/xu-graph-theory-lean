import XuGraph.Chapter04.FlowCoordinates
import XuGraph.Chapter04.CostTable
import XuGraph.Chapter02.TreeCounts

namespace Xu.BlockedCycles
open Finset FlowTable Matrix

def T : FlowTable 0 3 where
  ends := fun _ => (0,1)
  limit := fun _ => 1
  connected := by apply DGraph.connected_index;unfold DGraph.Adj DGraph.Arc;decide

abbrev N := T.network
abbrev D := N.graph
def F : Finset (Fin 3) := {0}
def j : ↥(Fᶜ : Finset (Fin 3)) := ⟨1,by decide⟩

theorem tree : D.underlying.SpanningTree F := by
  apply D.underlying.small_span
  · change (D.onEdges F).underlying.Connected
    apply (D.onEdges F).connected_underlying.mp
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel
  decide

theorem basis : D.underlying.SpanningForest F := D.underlying.tree_as_forest tree

def a : Fin 3 → ℕ := ![1,0,0]
def b : Fin 3 → ℕ := ![0,1,0]
def c : Fin 3 → ℕ := ![0,0,1]
def ab : Fin 3 → ℕ := ![1,1,0]
def ac : Fin 3 → ℕ := ![1,0,1]

theorem same (f g : Fin 3 → ℕ) (v : T.sent f 0 = T.sent g 0) :
    N.value (lift f) = N.value (lift g) := by
  change T.network.net _ 0 = T.network.net _ 0
  have z (u : Fin 3 → ℕ) : T.received u 0 = 0 := by
    simp [FlowTable.received,T]
  rw [T.net_lift,T.net_lift,v,z,z]

theorem row : (D.cycleMatrix basis).row j = ![-1,1,0] := by
  refine D.cycle_determined basis (D.mem_cycleSpace.mp (D.cycle_rows basis j).1) ?_ ?_
  · have u := N.difference_cycle (T.valid (f := a) (by decide)).1
      (T.valid (f := b) (by decide)).1 (same _ _ (by decide))
    rwa [show lift b - lift a = ![-1,1,0] by ext i;fin_cases i <;> norm_num [a,b,lift]] at u
  intro i m
  let k : ↥(Fᶜ : Finset (Fin 3)) := ⟨i,mem_compl.mpr m⟩
  apply (D.cycle_identity basis j k).trans
  simp only [k,j,Subtype.mk.injEq]
  fin_cases i <;> first | rfl | exact (m (by decide)).elim

def fw : D.paired.DirectedWalk 0 0 :=
  .cons (y := 1) (1,false) rfl (.cons (0,true) rfl (.nil _))

def bw : D.paired.DirectedWalk 0 0 :=
  .cons (y := 1) (0,false) rfl (.cons (1,true) rfl (.nil _))

theorem signs : D.SignedPath fw ∧ D.SignedPath bw := by
  unfold DGraph.SignedPath
  decide +kernel

def P := T.priced ![4,1,1]
def Q := T.priced ![1,4,4]

theorem positive_case :
    P.Cheapest (lift c) ∧ P.Cheapest (lift b) ∧ N.value (lift c) = N.value (lift b) ∧
    lift b j - lift c j = 1 ∧ P.room (lift c) fw (by decide) = 0 ∧
    P.charge fw = -3 ∧ P.term basis (lift c) (lift b) j = -3 := by
  have h := T.cheapest ![4,1,1] c (by decide) ![0,1] (by decide)
  refine ⟨h,T.cheapest ![4,1,1] b (by decide) ![0,1] (by decide),same c b (by decide),?_,?_,?_,?_⟩
  · norm_num [lift,b,c,j]
  · refine le_antisymm ((P.room_lower _ (0,true) (by decide)).trans ?_) (P.room_nonneg h.1.1 _)
    change lift c 0 ≤ 0
    norm_num [lift,c]
  · norm_num [CostNetwork.charge,Chain.pathWeight,Chain.edges,CostNetwork.rate,fw,P,priced]
  rw [CostNetwork.term]
  erw [row]
  norm_num [dotProduct,Fin.sum_univ_succ,lift,b,c,j,P,priced]

theorem negative_case :
    Q.Cheapest (lift ab) ∧ Q.Cheapest (lift ac) ∧ N.value (lift ab) = N.value (lift ac) ∧
    lift ac j - lift ab j = -1 ∧ Q.room (lift ac) bw (by decide) = 0 ∧
    Q.charge fw = 3 ∧ Q.charge bw = -3 ∧ Q.term basis (lift ab) (lift ac) j = -3 := by
  have h := T.cheapest ![1,4,4] ac (by decide) ![0,4] (by decide)
  refine ⟨T.cheapest ![1,4,4] ab (by decide) ![0,4] (by decide),h,same ab ac (by decide),?_,?_,?_,?_,?_⟩
  · norm_num [lift,ab,ac,j]
  · refine le_antisymm ((Q.room_lower _ (0,false) (by decide)).trans ?_) (Q.room_nonneg h.1.1 _)
    change (↑(T.limit 0) : ℝ) - lift ac 0 ≤ 0
    norm_num [lift,T,ac]
  · norm_num [CostNetwork.charge,Chain.pathWeight,Chain.edges,CostNetwork.rate,fw,Q,priced]
  · norm_num [CostNetwork.charge,Chain.pathWeight,Chain.edges,CostNetwork.rate,bw,Q,priced]
  rw [CostNetwork.term]
  erw [row]
  norm_num [dotProduct,Fin.sum_univ_succ,lift,ab,ac,j,Q,priced]

def Z := T.priced ![4,0,1]

theorem endpoints_only :
    Z.net.Flow (lift a) ∧ Z.AugmentingCycle (lift a) fw ∧ Z.charge fw = -4 ∧
    lift a 0 = Z.net.weight 0 ∧ lift a 1 = 0 ∧
    ¬ Z.available (lift a) (0,false) ∧ ¬ Z.available (lift a) (1,true) ∧
    Z.rate (1,false) = 0 := by
  refine ⟨(T.valid (f := a) (by decide)).1,⟨by decide,signs.1,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro e m
    simp [fw,Chain.edges] at m
    rcases m with rfl|rfl <;>
      norm_num [CapacityNetwork.residual,Z,priced,network,T,lift,a]
  all_goals norm_num [CostNetwork.charge,Chain.pathWeight,Chain.edges,CostNetwork.rate,fw,
    CostNetwork.available,CapacityNetwork.residual,Z,priced,network,T,lift,a]

end Xu.BlockedCycles
