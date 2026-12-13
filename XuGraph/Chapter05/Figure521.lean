import XuGraph.Chapter05.TourChecks

namespace Xu.Salesman
open Finset

theorem check_complete {V E : Type*} {G : UGraph V E} (l : ∀ e, ¬ (G.ends e).IsDiag)
    (f : ∀ e g, G.ends e = G.ends g → e = g)
    (a : ∀ i j, i ≠ j → ∃ e, G.ends e = s(i,j)) : G.Complete :=
  ⟨⟨l,fun _ _ t => f _ _ t⟩,a⟩

namespace Triangle

abbrev I := Fin 3
def graph : DGraph I (Fin 3) := ⟨inferInstance,![(0,1),(0,2),(1,2)]⟩
def cost : I → I → ℕ := ![![0,1,1],![1,0,3],![1,3,0]]
def length : I → I → ℕ := ![![0,1,1],![1,0,2],![1,2,0]]
def weight := prices graph cost

theorem complete : graph.underlying.Complete :=
  check_complete (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem metric : Distances length := by constructor <;> decide +kernel

theorem closure : Closure graph.underlying weight length :=
  check_closure graph metric (by decide +kernel) (by decide +kernel)

def cyc : graph.underlying.Walk 0 0 :=
  .cons (y := 1) 0 (by decide) (.cons (y := 2) 2 (by decide) (.cons 1 (by decide) (.nil _)))

def trip : graph.underlying.Walk 0 0 :=
  .cons (y := 1) 0 (by decide) (.cons (y := 0) 0 (by decide)
    (.cons (y := 2) 1 (by decide) (.cons 1 (by decide) (.nil _))))

theorem cycle : BestCycle weight cyc ∧ cyc.pathWeight weight = 5 := by
  refine ⟨(price_edges graph (d := cost) (by decide +kernel)).best_cycle ?_ ?_,by decide +kernel⟩
  · unfold Chain.HamiltonCycle Chain.IsCycle Chain.Trail
    decide +kernel
  exact solved (by decide +kernel)

theorem route : BestRoute weight trip ∧ trip.pathWeight weight = 4 := by
  have t : BestTour length 0 [1,2] := solved (by decide +kernel)
  refine ⟨⟨by unfold Route;decide +kernel,fun _ _ b => ?_⟩,by decide +kernel⟩
  exact (show trip.pathWeight weight = via length 0 [1,2] 0 by decide +kernel).trans_le
    (lower_route closure (fun _ => Nat.zero_le _) t b)

theorem shortcut_edge : cost 1 2 > cost 1 0 + cost 0 2 ∧ length 1 2 = 2 ∧
    BestTour length 0 [1,2] ∧ via length 0 [1,2] 0 = 4 :=
  ⟨by decide,by decide,solved (by decide +kernel),by decide⟩

end Triangle

namespace Square

abbrev I := Fin 4
def graph : DGraph I (Fin 6) :=
  ⟨inferInstance,![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]⟩
def cost : I → I → ℕ := ![![0,1,3,1],![1,0,1,2],![3,1,0,1],![1,2,1,0]]
def length : I → I → ℕ := ![![0,1,2,1],![1,0,1,2],![2,1,0,1],![1,2,1,0]]
def weight := prices graph cost

theorem complete : graph.underlying.Complete :=
  check_complete (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem metric : Distances length := by constructor <;> decide +kernel

theorem closure : Closure graph.underlying weight length :=
  check_closure graph metric (by decide +kernel) (by decide +kernel)

def boundary : graph.underlying.Walk 0 0 :=
  .cons (y := 1) 0 (by decide) (.cons (y := 2) 1 (by decide)
    (.cons (y := 3) 2 (by decide) (.cons 3 (by decide) (.nil _))))

theorem counter : cost 0 2 > cost 0 1 + cost 1 2 ∧ BestCycle weight boundary ∧
    BestRoute weight boundary ∧ BestTour length 0 [1,2,3] ∧
    boundary.pathWeight weight = via length 0 [1,2,3] 0 ∧ boundary.pathWeight weight = 4 := by
  have t : BestTour length 0 [1,2,3] := solved (by decide +kernel)
  have h : boundary.HamiltonCycle := by
    unfold Chain.HamiltonCycle Chain.IsCycle Chain.Trail
    decide +kernel
  have e : boundary.pathWeight weight = via length 0 [1,2,3] 0 := by decide +kernel
  refine ⟨by decide,(price_edges graph (d := cost) (by decide +kernel)).best_cycle h ?_,
    ⟨h.2,fun _ _ b => e.trans_le (lower_route closure (fun _ => Nat.zero_le _) t b)⟩,
    t,e,by decide +kernel⟩
  exact solved (by decide +kernel)

end Square
end Xu.Salesman
