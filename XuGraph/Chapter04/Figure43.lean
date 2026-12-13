import XuGraph.Chapter04.FlowRemainder
import XuGraph.Chapter04.BookFlows

namespace Xu.Figure43
open Finset FlowTable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

def network : FlowTable 6 15 where
  ends := ![(0,1),(0,2),(0,3),(1,2),(3,2),(1,4),(4,2),(2,5),(2,6),(6,3),(4,5),(6,5),(4,7),(5,7),(6,7)]
  limit := fun _ => 1
  connected := by
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel

def f : Fin 15 → ℕ := ![1,1,1,0,1,1,0,1,1,0,0,0,1,1,1]
def S : Finset (Fin 8) := {0,1,2,3}

abbrev D := network.graph

theorem side : IsSide (n := 6) S := by decide
theorem valid : network.Valid f := by decide +kernel

theorem optimum :
    let N := network.network
    let C := network.cut S side
    N.Maximum (lift f) ∧ N.Minimum C ∧ N.value (lift f) = 3 ∧ N.capacity C = 3 := by
  simpa only [Nat.cast_ofNat] using network.solution (f := f) (k := 3)
    valid side (by decide +kernel) (by decide +kernel)

theorem cuts : network.crossing S = {5,7,8} ∧ (sides 6).card = 64 ∧
    ((sides 6).image network.crossing).card = 64 ∧
    ((sides 6).filter (fun s => network.cost s = 3)).card = 10 := by decide +kernel

def L : List (D.DirectedWalk 0 7) := [
  .cons 0 (y := 1) rfl (.cons 5 (y := 4) rfl (.cons 12 rfl (.nil 7))),
  .cons 1 (y := 2) rfl (.cons 7 (y := 5) rfl (.cons 13 rfl (.nil 7))),
  .cons 2 (y := 3) rfl (.cons 4 (y := 2) rfl
    (.cons 8 (y := 6) rfl (.cons 14 rfl (.nil 7))))]

def routes := L.map (fun p => p.edges.map Fin.val)

theorem paths : (L.flatMap Chain.edges).Nodup ∧ (∀ p ∈ L, p.Path) ∧
    ∀ e, e ∈ L.flatMap Chain.edges ↔ f e = 1 := by
  refine ⟨by decide,?_,by decide +kernel⟩
  simp only [L,List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl|rfl) <;> unfold Chain.Path Chain.Trail <;> decide

theorem value : Chain.eta D.step 0 7 = 3 := by
  have a : Chain.EdgePaths D.step 0 7 3 := ⟨L,rfl,paths.1,paths.2.1⟩
  apply a.best
  intro i w
  refine le_trans (D.packing_le_out (S := ↑S) side.1 side.2 w) ?_
  rw [D.out_fin]
  decide +kernel

end Xu.Figure43
