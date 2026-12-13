import XuGraph.Chapter04.IndexedCuts

namespace Xu.RouteExamples
open Finset
set_option maxHeartbeats 1400000

def D : DGraph (Fin 6) (Fin 9) :=
  ⟨inferInstance,![(0,2),(2,3),(3,4),(4,5),(5,1),(1,2),(1,4),(3,0),(5,0)]⟩

def along : D.DirectedWalk 0 1 :=
  .cons 0 (y := 2) rfl (.cons 1 (y := 3) rfl (.cons 2 (y := 4) rfl
    (.cons 3 (y := 5) rfl (.cons 4 rfl (.nil 1)))))

def left : D.DirectedWalk 1 0 :=
  .cons 5 (y := 2) rfl (.cons 1 (y := 3) rfl (.cons 7 rfl (.nil 0)))

def right : D.DirectedWalk 1 0 :=
  .cons 6 (y := 4) rfl (.cons 3 (y := 5) rfl (.cons 8 rfl (.nil 0)))

theorem meet : D.AlwaysMeet 0 1 := by
  intro p q _ _
  have a := D.cut_forces p {0,2} (by decide) (by decide) 1 (by decide +kernel)
  have b := D.cut_forces p {0,2,3,4} (by decide) (by decide) 3 (by decide +kernel)
  obtain ⟨e,i,h|h⟩ := D.cut_hits q {1,2,4} (by decide) (by decide) (fun e => e = 1 ∨ e = 3)
    (by decide +kernel)
  · exact ⟨_,h.symm ▸ a,i⟩
  exact ⟨_,h.symm ▸ b,i⟩

theorem no_common : ¬ D.SharedArc 0 1 := by
  rintro ⟨e,_,j⟩
  have m : ∀ i ∈ left.edges, i ∉ right.edges := by decide
  exact m e (j left (by unfold Chain.Path Chain.Trail;decide))
    (j right (by unfold Chain.Path Chain.Trail;decide))

theorem separate_not_joint :
    1 ≤ Chain.eta D.step 0 1 ∧ 1 ≤ Chain.eta D.step 1 0 ∧ ¬ D.BothWays 0 1 1 :=
  ⟨D.path_at_one (by decide) along (by unfold Chain.Path Chain.Trail;decide),
    D.path_at_one (by decide) left (by unfold Chain.Path Chain.Trail;decide),
    D.not_joint meet⟩

def arc : DGraph Bool Unit := ⟨inferInstance,fun _ => (false,true)⟩

theorem no_return : Chain.EdgePaths arc.step false true 1 ∧
    ¬ Chain.EdgePaths arc.step true false 1 ∧
    1 ≤ Chain.eta arc.step false true ∧ arc.inSize {false} = 0 := by
  let p : arc.DirectedWalk false true := .cons () rfl (.nil true)
  have s : p.Path := by unfold Chain.Path Chain.Trail;decide
  have r : arc.inSize {false} = 0 := by
    rw [show ({false} : Set Bool) = ↑({false} : Finset Bool) by simp,arc.in_fin]
    decide
  refine ⟨p.one s,fun h => ?_,arc.path_at_one (by decide) p s,r⟩
  have a := arc.packing_le_out (S := ({false} : Set Bool)ᶜ) (by simp) (by simp) h
  rw [arc.complement_out,r] at a
  omega

def star : DGraph (Fin 4) (Fin 6) :=
  ⟨inferInstance,![(0,1),(1,0),(0,2),(2,0),(0,3),(3,0)]⟩

theorem star_counter : star.Connected ∧ star.Balanced ∧
    star.outDegree 0 = star.inDegree 1 + 2 ∧ Chain.eta star.step 0 1 < 2 := by
  refine ⟨?_,?_,by decide +kernel,?_⟩
  · apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel
  · unfold DGraph.Balanced DGraph.BalancedAt
    decide +kernel
  refine lt_of_le_of_lt (star.eta_upper (S := ↑({0,2,3} : Finset (Fin 4)))
    (by decide) (by decide)) ?_
  rw [star.out_fin]
  decide +kernel

def empty : DGraph Bool Empty := ⟨inferInstance,Empty.elim⟩

theorem empty_counter : empty.Balanced ∧ empty.AlwaysMeet false true ∧
    ¬ empty.SharedArc false true := by
  refine ⟨fun v => by simp [DGraph.BalancedAt,DGraph.outDegree,DGraph.inDegree],?_,?_⟩
  · intro p
    obtain ⟨e,_⟩ := p.leave (S := {false}) rfl (by simp)
    exact e.elim
  exact fun ⟨e,_⟩ => e.elim

end Xu.RouteExamples
