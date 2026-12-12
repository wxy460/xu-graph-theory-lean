import XuGraph.Chapter01.EulerExamples
import XuGraph.Chapter01.EvenCycles
import XuGraph.Chapter01.GirthFive

namespace Xu.UGraph
open Finset SimpleGraph
variable {V E : Type*} [Nonempty V] [Fintype V] [Fintype E] [DecidableEq V]
  (G : UGraph V E) {k : ℕ}

abbrev complementOf (s : G.Simple) := asGraph (G.toSimpleGraph s)ᶜ

theorem complement_euler_iff (s : G.Simple) :
    (G.complementOf s).Eulerian ↔ (G.toSimpleGraph s)ᶜ.Connected ∧
      ∀ v, Even (G.order - 1 - G.degree v) := by
  classical
  rw [complementOf,asGraph_euler_iff]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  rw [degree_compl,← G.simple_degree s]
  rfl

theorem complement_trail_iff (s : G.Simple) :
    Chain.HasEulerTrail (G.complementOf s).step ↔ (G.toSimpleGraph s)ᶜ.Connected ∧
      #{v | Odd (G.order - 1 - G.degree v)} ≤ 2 := by
  classical
  rw [complementOf,asGraph_trail_iff]
  refine and_congr_right fun _ => ?_
  have eq (v : V) : (G.toSimpleGraph s)ᶜ.degree v = G.order - 1 - G.degree v := by
    rw [degree_compl,← G.simple_degree s]
    rfl
  simp [eq]

theorem regular_complement_euler (s : G.Simple) (c : G.Connected) (r : G.Regular k)
    (no : ¬G.Eulerian) (hc : (G.toSimpleGraph s)ᶜ.Connected) : (G.complementOf s).Eulerian := by
  classical
  have odd := Nat.not_even_iff_odd.mp (mt (G.regular_euler_iff c r).mpr no)
  have even := G.odd_regular_even_order odd r
  refine (G.complement_euler_iff s).mpr ⟨hc,?_⟩
  intro v
  have lt : G.degree v < G.order := by
    rw [G.simple_degree s]
    exact (G.toSimpleGraph s).degree_lt_card_verts v
  rw [r] at lt ⊢
  rw [Nat.even_iff] at even ⊢
  rw [Nat.odd_iff] at odd
  omega

end Xu.UGraph

namespace Xu.EulerExamples
open UGraph Finset SimpleGraph

theorem both_euler : (cycleGraph 4).Eulerian ∧
    ((cycleGraph 4).complementOf pentagon.1).Eulerian := by
  let H := ((cycleGraph 4).toSimpleGraph pentagon.1)ᶜ
  have short : ∀ a b, a = b ∨ H.Adj a b ∨ ∃ z, H.Adj a z ∧ H.Adj z b := by
    unfold H
    simp only [compl_adj,toSimpleGraph_adj]
    decide +kernel
  refine ⟨cycle_euler 4,((cycleGraph 4).complement_euler_iff _).mpr ⟨?_,?_⟩⟩
  · constructor
    intro a b
    apply (reachable_iff_reflTransGen _ _).mpr
    rcases short a b with rfl|m|⟨z,p,q⟩
    · exact .refl
    · exact .single m
    exact .tail (.single p) q
  intro v
  rw [pentagon.2.1 v]
  decide

theorem square_simple : (cycleGraph 3).Simple := by
  unfold Simple Loop Function.Injective
  decide +kernel

theorem only_original : (cycleGraph 3).Eulerian ∧
    ¬((cycleGraph 3).complementOf square_simple).Eulerian := by
  refine ⟨cycle_euler 3,?_⟩
  intro h
  have bad := (((cycleGraph 3).complement_euler_iff _).mp h).2 0
  exact (by decide +kernel : ¬Even ((cycleGraph 3).order - 1 - (cycleGraph 3).degree 0)) bad

theorem path_six_simple : (pathGraph 5).Simple := by
  unfold Simple Loop Function.Injective
  decide +kernel

theorem only_open_trail : ¬(pathGraph 5).Eulerian ∧
    ¬((pathGraph 5).complementOf path_six_simple).Eulerian ∧
    Chain.HasEulerTrail (pathGraph 5).step ∧
    ¬Chain.HasEulerTrail ((pathGraph 5).complementOf path_six_simple).step := by
  let P := pathGraph 5
  have no : ¬Chain.HasEulerTrail (P.complementOf path_six_simple).step := by
    intro h
    have c := ((P.complement_trail_iff path_six_simple).mp h).2
    exact (by decide +kernel : ¬#{v | Odd ((pathGraph 5).order - 1 - (pathGraph 5).degree v)} ≤ 2) c
  refine ⟨?_,fun h => no h.hasTrail,⟨_,_,path_euler 5⟩,no⟩
  intro h
  exact (by decide +kernel : ¬ Even ((pathGraph 5).degree 0)) ((P.euler_iff.mp h).2 0)

def diagonal := (cycleGraph 3).addEdge 0 2

theorem delete_diagonal : diagonal.Simple ∧ (∃ x y, x ≠ y ∧ Chain.EulerFrom diagonal.step x y) ∧
    (diagonal.deletedEdge none).Eulerian := by
  have s : diagonal.Simple := by unfold Simple Loop Function.Injective;decide +kernel
  have c := ((cycleGraph 3).euler_iff.mp (cycle_euler 3)).1
  refine ⟨s,diagonal.euler_open_iff.mpr
    ⟨(cycleGraph 3).connected_addEdge c _ _,by decide +kernel⟩,?_⟩
  apply ((diagonal.deletedEdge none).euler_iff).mpr
  constructor
  · intro a b
    refine Relation.ReflTransGen.mono ?_ (c a b)
    rintro u v ⟨e,h⟩
    exact ⟨⟨some e,by simp⟩,h⟩
  intro v
  have eq := diagonal.degree_deleted s none v
  have val : ∀ u, (diagonal.degree u = 2 + if diagonal.Inc none u then 1 else 0) := by
    decide +kernel
  rw [val] at eq
  rw [Nat.add_right_cancel eq]
  exact even_two

end Xu.EulerExamples
