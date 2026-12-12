import XuGraph.Chapter01.ArcThreshold
import XuGraph.Chapter01.HamiltonPolygons
import XuGraph.Chapter01.MooreExamples
import XuGraph.Chapter01.MultipleCycle

namespace Xu.DGraph
open Finset

theorem four_cycle_converses :
    let D := cycleGraph 3
    D.Simple ∧ D.Hamiltonian ∧ D.Strong ∧ (∃ x y, Chain.HamiltonPath D.step x y) ∧
    ¬D.MeynielCondition ∧ ¬D.GhouilaHouriCondition ∧ ¬D.NashWilliamsCondition ∧
      ¬D.Tournament ∧ ¬D.WoodallCondition := by
  intro D
  have ham : D.Hamiltonian :=
    Chain.circular_order D.compatible (by decide) (fun i => ⟨i,rfl⟩)
  have reg : D.Regular 1 := cycle_regular 3
  have ord : D.order = 4 := by decide
  have deg (i : Fin 4) : D.degree i = 2 := by rw [degree,(reg i).1,(reg i).2]
  have miss : ¬D.Adj 0 2 := by
    unfold Adj Arc D cycleGraph
    decide +kernel
  refine ⟨?_,ham,D.hamilton_strong ham,ham.path D.compatible,?_,?_,?_,?_,?_⟩
  · exact ⟨by unfold D cycleGraph Loop tail head;decide +kernel,fun _ _ e => congrArg Prod.fst e⟩
  · intro h
    have k := h 0 2 (by decide) miss
    rw [deg,deg,ord] at k
    omega
  · intro h
    have k := h 0
    rw [deg,ord] at k
    omega
  · intro h
    have lo : D.minOut ≤ D.outDegree 0 := inf'_le D.outDegree (mem_univ 0)
    have le : D.minDegree ≤ D.minOut := min_le_left _ _
    rw [(reg 0).1] at lo
    rw [NashWilliamsCondition,ord] at h
    omega
  · intro h
    have eq := D.tournament_degree h 0
    rw [(reg 0).1,(reg 0).2,ord] at eq
    omega
  intro h
  have le := h 0 2 (by decide) (fun a => miss (.inl a))
  rw [(reg 0).1,(reg 2).2,ord] at le
  omega

theorem double_triangle_counter :
    (∀ x y, ¬doubledCycle.Arc x y →
      doubledCycle.order + 1 ≤ doubledCycle.outDegree x + doubledCycle.inDegree y) ∧
    ¬Chain.HamiltonConnected doubledCycle.step := by
  constructor
  · intro x y _
    have o : doubledCycle.minOut ≤ doubledCycle.outDegree x := inf'_le doubledCycle.outDegree (mem_univ x)
    have i : doubledCycle.minIn ≤ doubledCycle.inDegree y := inf'_le doubledCycle.inDegree (mem_univ y)
    change 2+2 ≤ _
    exact Nat.add_le_add (doubledCycle_degrees.2.1.trans o) (doubledCycle_degrees.2.2.trans i)
  intro h
  obtain ⟨p,⟨_,all⟩,nd⟩ := h 0 1 (by decide)
  have len := p.span_length nd all
  rw [Fintype.card_fin] at len
  have arc {x y} {e} (a : doubledCycle.step e x y) : y = x + 1 := by
    change (e.1,e.1+1) = (x,y) at a
    cases a
    rfl
  cases p with
  | cons e s q =>
    cases q with
    | nil => exact (by decide : (1:ℕ)+1 ≠ 3) len
    | cons f t r =>
      change r.length + 1 + 1 + 1 = 3 at len
      have eq := r.zero_endpoints (by omega)
      rw [arc t,arc s] at eq
      exact (by decide : (0:Fin 3)+1+1 ≠ 1) eq

end Xu.DGraph
