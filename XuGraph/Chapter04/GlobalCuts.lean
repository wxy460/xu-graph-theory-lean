import XuGraph.Chapter04.SmallConnectivity
import XuGraph.Chapter02.CutExamples

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*}

namespace DGraph
variable (D : DGraph V E)

theorem directional (h : D.Strong) {S : Set V} (p : D.DirectedCut S) :
    (D.outCut S).Nonempty ∧ (D.inCut S).Nonempty := D.strong_iff_cuts.mp h _ p.1 p.2

theorem empty_direction (h : ¬D.Strong) : ∃ S, D.DirectedCut S ∧ D.outCut S = ∅ := by
  rw [strong_iff_cut] at h
  push Not at h
  obtain ⟨S,a,b,g⟩ := h
  exact ⟨S,⟨a,b⟩,g⟩

theorem separating_nonempty {S : Finset V} (h : D.Separating S) : S.Nonempty := by
  by_contra! e
  obtain ⟨s,p⟩ := h
  rw [e,Chain.disconnects_iff] at p
  obtain ⟨x,_,y,_,n⟩ := p
  exact n (Chain.avoid_empty.mpr (s x y))

theorem k_separator_exists [Fintype V] (h : D.Strong) (m : ∃ x y, x ≠ y ∧ ¬D.Arc x y) :
    ∃ S, D.KSeparator S := by
  obtain ⟨S,i,j⟩ := Chain.connectivity_noncomplete (R := D.step) m
  exact ⟨S,⟨h,i⟩,j⟩

end DGraph

namespace UGraph
variable (G : UGraph V E)

def Separating (S : Finset V) := G.Connected ∧ Chain.Disconnects G.step S

theorem paired_separating (S : Finset V) : G.symmetric.Separating S ↔ G.Separating S := by
  unfold DGraph.Separating Separating Chain.Disconnects
  simp_rw [G.symmetric_strong,G.separator_transfer]

theorem paired_cut [Fintype E] (c : G.Connected) (S : Set V) :
    G.IsCut (G.cutFin S) ↔ G.symmetric.DirectedCut S := by
  constructor
  · rintro ⟨_,e,i⟩
    obtain ⟨x,u,y,v,_⟩ := G.mem_cutFin.mp i
    exact ⟨⟨_,u⟩,⟨_,v⟩⟩
  rintro ⟨a,b⟩
  obtain ⟨e,m⟩ := G.connected_iff_cut.mp c S a b
  exact ⟨⟨S,fun _ => G.mem_cutFin⟩,e,G.mem_cutFin.mpr m⟩

end UGraph

namespace CutExamples

theorem one_direction : triangle.Strong ∧ triangle.DirectedCut {0} ∧
    triangle.outCut {0} = {0} ∧ ¬triangle.underlying.CutEdges {0} := by
  refine ⟨directed_triangle.1,⟨⟨0,rfl⟩,⟨1,by decide⟩⟩,?_,?_⟩
  · ext e
    change (triangle.tail e = 0 ∧ triangle.head e ≠ 0) ↔ e = 0
    fin_cases e <;> decide
  rintro ⟨S,f⟩
  have a := (f 0).trans (triangle.underlying.sides (x := 0) (y := 1) rfl)
  have b := (f 1).trans (triangle.underlying.sides (x := 1) (y := 2) rfl)
  have d := (f 2).trans (triangle.underlying.sides (x := 2) (y := 0) rfl)
  exact (a.mp (mem_singleton_self 0))
    (((not_not.mp (mt b.mpr (by decide))).trans (not_not.mp (mt d.mpr (by decide)))).symm)

end CutExamples
end Xu
