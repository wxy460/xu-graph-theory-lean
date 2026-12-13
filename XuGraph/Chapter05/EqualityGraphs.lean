import XuGraph.Chapter05.AssignmentCases
import XuGraph.Chapter05.HungarianExamples

namespace Xu.Assignment.Cases
open Finset Hungarian

def firstLabel := Assignment.trivial original
def bookTree : Tree 5 := ⟨{0,2,3},{1,2},fun _ => []⟩
def secondLabel := update original firstLabel bookTree
def minLabel : Label 5 ℤ := ⟨![2,4,3,4,3],![1,0,1,1,2]⟩

def bookMax : I → I := ![3,0,2,1,4]
def bookOther : I → I := ![2,4,1,0,3]
def bookMin : I → I := ![4,2,3,0,1]

def diagram {m} (d : MatchTable 5 5 m) :=
  (List.ofFn d.edges).toFinset

set_option maxRecDepth 6000

theorem figure516a : (∀ i, firstLabel.x i = (![5,2,4,1,3] : I → ℤ) i) ∧
    (∀ j, firstLabel.y j = 0) ∧
    (allowed original firstLabel).toFinset = diagram fig514 := by
  decide +kernel

theorem figure516d :
    bookTree.S = Hungarian.first.final.state.S ∧ bookTree.T = Hungarian.first.final.state.T ∧
    neighbors original firstLabel bookTree.S = bookTree.T ∧
    alpha original firstLabel bookTree = 1 ∧
    (∀ i, secondLabel.x i = (![4,2,3,0,3] : I → ℤ) i) ∧
    (∀ j, secondLabel.y j = (![0,1,1,0,0] : I → ℤ) j) ∧
    (allowed original secondLabel).toFinset = diagram fig515 ∧
    (fig515.chosen.image fig515.edges = diagonal bookMax) := by
  decide +kernel

theorem certificate {w : Board 5 ℤ} {u : Label 5 ℤ} {p : I → I}
    (h : IsDiagonal p) (f : Feasible w u) (e : ∀ i, Tight w u (i,p i)) :
    MaxWeight w (diagonal p) := by
  refine Assignment.maximum (diagonal_iff.mpr h) f ?_
  rintro ⟨i,j⟩ m
  rw [mem_diagonal] at m
  exact (show p i = j from m) ▸ e i

theorem maxima : MaxWeight original (diagonal bookMax) ∧ weight original (diagonal bookMax) = 14 ∧
    MaxWeight original (diagonal bookOther) ∧ weight original (diagonal bookOther) = 14 ∧
    Disjoint (diagonal bookMax) (diagonal bookOther) := by
  have f : Feasible original secondLabel := by unfold Feasible;decide +kernel
  refine ⟨certificate ?_ f ?_,by decide +kernel,certificate ?_ f ?_,by decide +kernel,?_⟩
  · unfold IsDiagonal
    rw [← Finite.injective_iff_bijective]
    unfold Function.Injective
    decide +kernel
  · unfold Tight;decide +kernel
  · unfold IsDiagonal
    rw [← Finite.injective_iff_bijective]
    unfold Function.Injective
    decide +kernel
  · unfold Tight;decide +kernel
  rw [Finset.disjoint_iff_inter_eq_empty]
  decide +kernel

theorem figure517 : Feasible (transform 5 original) minLabel ∧
    MaxWeight (transform 5 original) (diagonal bookMin) ∧
    weight (transform 5 original) (diagonal bookMin) = 21 ∧
    MinWeight original (diagonal bookMin) ∧ weight original (diagonal bookMin) = 4 := by
  have f : Feasible (transform 5 original) minLabel := by unfold Feasible;decide +kernel
  have d : IsDiagonal bookMin := by
    unfold IsDiagonal
    rw [← Finite.injective_iff_bijective]
    unfold Function.Injective
    decide +kernel
  have p := certificate d f (by unfold Tight;decide +kernel)
  exact ⟨f,p,by decide +kernel,(conversion 5).mp p,by decide +kernel⟩

theorem range_of_weights {M} (m : Perfect (n := 5) M) : 4 ≤ weight original M ∧
    weight original M ≤ 14 :=
  ⟨figure517.2.2.2.2.symm.trans_le (figure517.2.2.2.1.2 M m),
    (maxima.1.2 M m).trans_eq maxima.2.1⟩

theorem one_run :
    let r := kuhnMunkres original
    r.answer = diagonal (![1,4,2,0,3] : I → I) ∧
    (∀ i, r.price.x i = secondLabel.x i) ∧ (∀ j, r.price.y j = secondLabel.y j) ∧
    r.answer ≠ diagonal bookMax ∧ r.answer ≠ diagonal bookOther ∧
    (kuhnMunkres (transform 5 original)).answer = diagonal (![4,2,3,1,0] : I → I) := by
  decide +kernel

end Xu.Assignment.Cases
