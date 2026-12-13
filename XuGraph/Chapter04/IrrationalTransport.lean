import XuGraph.Chapter04.SpecifiedGain
import XuGraph.Chapter04.FlowTable
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic

namespace Xu.Endless
noncomputable section
abbrev E := Fin 17
abbrev V := Fin 8

def ratio := -Real.goldenConj

theorem irrational : Irrational ratio := Real.goldenConj_irrational.neg

theorem pos : 0 < ratio := neg_pos.mpr Real.goldenConj_neg
theorem small : ratio < 1 := by unfold ratio;linarith [Real.neg_one_lt_goldenConj]
theorem quadratic : ratio * ratio = 1 - ratio := by
  unfold ratio
  nlinarith [Real.goldenConj_sq]

def graph : DGraph V E := ⟨inferInstance, fun i => #v[(1,4),(2,5),(3,6),
  (0,1),(0,2),(0,3),(4,2),(5,3),(6,1),(5,6),(6,4),(4,5),
  (3,7),(1,7),(2,7),(6,7),(0,7)][i]⟩

def cap (i : E) : ℝ :=
  if i = 1 then ratio else if i < 3 then 1 else if i = 16 then 10 else 6

def N : CapacityNetwork V E where
  graph := graph
  connected := by
    apply DGraph.connected_index (n := 6)
    unfold DGraph.Adj DGraph.Arc
    decide +kernel
  source := 0
  sink := 7
  distinct := by decide
  weight := cap
  nonneg := by
    intro i
    unfold cap
    split_ifs <;> first | exact pos.le | norm_num

def seed : graph.paired.DirectedWalk 0 7 :=
  .cons (y := 3) (5,false) rfl <| .cons (y := 6) (2,false) rfl <|
  .cons (15,false) rfl (.nil _)

def direct : graph.paired.DirectedWalk 0 7 := .cons (16,false) rfl (.nil _)

def first : graph.paired.DirectedWalk 0 7 :=
  .cons (y := 1) (3,false) rfl <| .cons (y := 4) (0,false) rfl <|
  .cons (y := 2) (6,false) rfl <| .cons (y := 5) (1,false) rfl <|
  .cons (y := 6) (9,false) rfl <| .cons (y := 3) (2,true) rfl <|
  .cons (12,false) rfl (.nil _)

def second : graph.paired.DirectedWalk 0 7 :=
  .cons (y := 3) (5,false) rfl <| .cons (y := 6) (2,false) rfl <|
  .cons (y := 1) (8,false) rfl <| .cons (y := 4) (0,false) rfl <|
  .cons (y := 5) (11,false) rfl <| .cons (y := 2) (1,true) rfl <|
  .cons (14,false) rfl (.nil _)

def third : graph.paired.DirectedWalk 0 7 :=
  .cons (y := 2) (4,false) rfl <| .cons (y := 5) (1,false) rfl <|
  .cons (y := 3) (7,false) rfl <| .cons (y := 6) (2,false) rfl <|
  .cons (y := 4) (10,false) rfl <| .cons (y := 1) (0,true) rfl <|
  .cons (13,false) rfl (.nil _)

def legs (n : ℕ) : graph.paired.DirectedWalk 0 7 :=
  if n % 3 = 0 then first else if n % 3 = 1 then second else third

theorem seed_step : N.Augmenting 0 seed ∧ N.bottleneck 0 seed = 1 := by
  apply N.step_of_residuals (by unfold Chain.Simple;decide +kernel) zero_lt_one
  · intro a ha
    simp [seed,Chain.edges] at ha
    rcases ha with rfl|rfl|rfl <;> simp +decide [CapacityNetwork.residual,N,cap]
  exact ⟨(2,false),by decide,by simp +decide [CapacityNetwork.residual,N,cap]⟩

theorem value_zero : N.value 0 = 0 := by simp [CapacityNetwork.value,CapacityNetwork.net]

theorem large : ∃ f, N.Flow f ∧ N.value f = 10 := by
  have s : N.Augmenting 0 direct ∧ N.bottleneck 0 direct = 10 := by
    apply N.step_of_residuals (by unfold Chain.Simple; decide +kernel) (by norm_num)
    · intro a ha
      obtain rfl : a = (16,false) := by simpa [direct,Chain.edges] using ha
      simp +decide [CapacityNetwork.residual,N,cap]
    exact ⟨(16,false),by decide,by simp +decide [CapacityNetwork.residual,N,cap]⟩
  obtain ⟨u,v⟩ := N.augmented N.zero_flow s.1
  exact ⟨_,u,by rw [v,value_zero,s.2,zero_add]⟩

end
end Xu.Endless
