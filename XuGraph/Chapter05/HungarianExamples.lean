import XuGraph.Chapter05.HungarianTable

namespace Xu.Hungarian
open Set

def fig514 : MatchTable 5 5 12 :=
  ⟨![(0,1),(1,0),(3,1),(0,2),(1,1),(1,3),(1,4),(2,1),(2,2),(3,2),(4,3),(4,4)],
    {0,1,8,11},{0,2,3}⟩

def fig515 : MatchTable 5 5 15 :=
  ⟨![(1,0),(3,1),(2,2),(0,1),(0,2),(0,3),(1,3),(1,4),(2,1),(3,0),
    (3,2),(3,3),(3,4),(4,3),(4,4)],{0,1,2,5,14},∅⟩

def initial514 : Finset (Fin 12) := {4,8,11}
def initial515 : Finset (Fin 15) := {5,9,14}

def left : MatchTable 5 5 10 :=
  ⟨![(0,0),(1,2),(2,1),(3,1),(3,3),(3,4),(4,2),(4,3),(0,1),(0,2)],{0,1,2,5,7},∅⟩

def right : MatchTable 6 6 12 :=
  ⟨![(0,1),(1,0),(2,1),(3,0),(3,2),(5,3),(0,5),(4,0),(4,2),(1,2),(5,4),(5,5)],
    {1,2,4,5,6},{1,3,4}⟩

def routeList {X Y E : Type*} (r : Report X Y E) :=
  r.rounds.map fun z => (z.2.path.getD []).reverse

def snapshots {X Y E : Type*} (r : Report X Y E) :=
  r.log.map fun z => z.2.past ++ [(z.2.state.S,z.2.state.T)]

def first := fig514.execute false initial514
def second := fig515.execute false initial515
def exerciseA := left.execute false ∅
def exerciseB := right.execute true ∅

set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

theorem starts : fig514.G.Matching initial514 ∧ fig515.G.Matching initial515 := by
  constructor
  · refine UGraph.FreeEdges.matching ?_ fig514.loopless ⟨4,by decide⟩
    simp only [UGraph.FreeEdges,UGraph.Inc,Finset.mem_coe]
    decide +kernel
  refine UGraph.FreeEdges.matching ?_ fig515.loopless ⟨5,by decide⟩
  simp only [UGraph.FreeEdges,UGraph.Inc,Finset.mem_coe]
  decide +kernel

theorem record514 : first.answer = fig514.chosen ∧ routeList first = [[0,4,1]] ∧
    snapshots first = [[({0},∅),({0,1},{1})],[({3},∅),({0,3},{1}),({0,2,3},{1,2})]] := by
  decide +kernel

theorem record515 : second.answer = fig515.chosen ∧ routeList second = [[0,9,1],[2]] ∧
    snapshots second = [[({1},∅),({1,3},{0})],[({2},∅)],[(∅,∅)]] := by
  decide +kernel

theorem failed : fig514.G.MaximumMatching first.answer ∧
    fig514.N first.final.state.S = first.final.state.T ∧ first.final.state.S.card = 3 ∧
    first.final.state.T.card = 2 ∧ ¬∃ M, fig514.G.PerfectMatching M := by
  have v : fig514.Valid := by decide +kernel
  rw [record514.1]
  exact ⟨(fig514.optimal v).1,by decide +kernel,by decide +kernel,by decide +kernel,
    fig514.no_perfect v (by decide)⟩

theorem succeeded : fig515.G.PerfectMatching second.answer := by
  rw [record515.1]
  exact (fig515.perfect (by decide +kernel)).mpr (by decide)

theorem left_result : exerciseA.answer = left.chosen ∧
    left.G.PerfectMatching exerciseA.answer := by
  have h : exerciseA.answer = left.chosen := by decide +kernel
  rw [h]
  exact ⟨rfl,(left.perfect (by decide +kernel)).mpr (by decide)⟩

theorem right_obstruction :
    let q := right.execute false ∅
    q.answer = {1,2,4,6} ∧ q.final.state.S = right.S ∧
    q.final.state.T = ({0,2} : Finset (Fin 6)) ∧ right.N right.S = q.final.state.T ∧
    ¬ right.G.MaximumMatching q.answer := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro u
  have z := u.2 _ (right.matching (by decide +kernel))
  rw [ncard_coe_finset,ncard_coe_finset] at z
  exact absurd z (by decide +kernel)

theorem right_result : exerciseB.answer = right.chosen ∧
    (right.execute false ∅).answer.card = 4 ∧
    ¬(∃ M, right.G.PerfectMatching M) ∧ right.G.PeakMatching exerciseB.answer ∧
    exerciseB.answer.card = 5 ∧ exerciseB.final.state.S = right.S ∧
    exerciseB.final.state.T = ({0,2} : Finset (Fin 6)) := by
  have h : exerciseB.answer = right.chosen := by decide +kernel
  have v : right.Valid := by decide +kernel
  rw [h]
  exact ⟨rfl,by decide +kernel,right.no_perfect v (by decide),right.peak v (by decide +kernel),
    by decide,by decide +kernel,by decide +kernel⟩

end Xu.Hungarian
