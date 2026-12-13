import XuGraph.Chapter06.EvenCover
import XuGraph.Chapter06.ThreeOrientation
import XuGraph.Chapter06.EdgeExamples

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace FlowFigures

def left : DGraph (Fin 4) (Fin 6) :=
  ⟨inferInstance,![(0,1),(0,2),(0,3),(2,1),(3,2),(1,3)]⟩

def first : Fin 6 → ℤ := ![1,-2,1,1,3,2]
def main := left.reverseEdges {1}
def positive : Fin 6 → ℤ := ![1,2,1,1,3,2]
def unit : Fin 6 → ℤ := ![-1,0,1,1,1,0]
def half : Fin 6 → ℤ := ![0,1,1,1,2,1]
def colors : Fin 6 → Fin 3 := ![2,1,0,0,2,1]

theorem check {I J : Type*} [Fintype J] [DecidableEq I] {A : DGraph I J} {v : J → ℤ}
    (a : ∀ x, (∑ i, if A.tail i = x then v i else 0) = ∑ i, if A.head i = x then v i else 0)
    (b : ∀ i, |v i| < (k : ℤ)) : A.KFlow k v :=
  ⟨DGraph.integer_iff.mpr fun x => by rw [DGraph.netFlux_sums,a,sub_self],b⟩

theorem left_tournament : left.Tournament ∧ main.Tournament := by
  unfold DGraph.Tournament UGraph.Complete UGraph.Simple UGraph.Loop Function.Injective UGraph.Adj
  decide +kernel

theorem revised : left.NZFlow 4 first ∧ DGraph.revise {1} first = positive ∧
    main.PositiveFlow 4 positive := by
  refine ⟨⟨check (by decide +kernel) (by decide +kernel),by decide +kernel⟩,
    funext (by decide +kernel),check (by decide +kernel) (by decide +kernel),by decide +kernel⟩

theorem auxiliary : main.KFlow 2 unit ∧ main.KFlow 3 half ∧
    (∀ i, 2 * half i = positive i + unit i) ∧
    (∀ i, unit i ≠ 0 ↔ Odd (positive i)) ∧
    (∀ i, Odd (positive i) ∨ Odd (half i)) := by
  refine ⟨check (by decide +kernel) (by decide +kernel),check (by decide +kernel) (by decide +kernel),
    by decide +kernel,?_,?_⟩ <;> simp only [Int.odd_iff] <;> decide +kernel

theorem colored : main.underlying.EdgeColoring 3 colors ∧
    ∀ i, (colors i = 2 ↔ ¬Odd (half i)) ∧ (colors i = 1 ↔ ¬Odd (positive i)) ∧
      (colors i = 0 ↔ Odd (positive i) ∧ Odd (half i)) := by
  unfold UGraph.EdgeColoring UGraph.EdgeAdj UGraph.Inc
  simp only [Int.odd_iff]
  decide +kernel

def petals : DGraph (Bool × Fin 5) (Fin 3 × Fin 5) :=
  ⟨inferInstance,fun ⟨t,i⟩ =>
    if t = 0 then ((false,i),(false,i+1))
    else if t = 1 then ((true,i),(true,i+2))
    else ((false,i),(true,i))⟩

def values (e : Fin 3 × Fin 5) : ℤ :=
  ![![4,2,4,1,3],![3,1,1,4,-1],![-1,2,-2,3,-2]] e.1 e.2

def support := univ.filter fun e => values e < 0
def arrows := petals.reverseEdges support

theorem oriented : petersen.IsOrientation petals := by
  apply UGraph.ext
  funext e
  rcases e with ⟨t,i⟩
  fin_cases t <;> rfl

set_option maxHeartbeats 1000000 in
theorem five : petersen.IsOrientation arrows ∧ arrows.PositiveFlow 5 (fun e => |values e|) := by
  have h : petals.NZFlow 5 values :=
    ⟨check (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  exact ⟨(petals.same_graph support).trans oriented,h.positive⟩

theorem threshold : ∀ k, petersen.HasNZFlow k ↔ 5 ≤ k := by
  intro k
  constructor
  · intro h
    by_contra! l
    have u := (UGraph.Cubic.four_flow UGraph.petersen_girth.2.1 UGraph.petersen_girth.1.1).mp (h.mono (by omega))
    rw [UGraph.Figure67.minimum.2] at u
    contradiction
  exact (show petersen.HasNZFlow 5 from ⟨_,five.1,_,five.2.nz⟩).mono

end FlowFigures

end
end Xu
