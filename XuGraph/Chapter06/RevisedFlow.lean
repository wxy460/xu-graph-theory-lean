import XuGraph.Chapter06.IntegerFlow
import XuGraph.Chapter01.Counting

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph
variable [DecidableEq E] {B : Finset E}

def revise (B : Finset E) (f : E → ℤ) (i : E) := if i ∈ B then -f i else f i

theorem revise_twice (B : Finset E) (f : E → ℤ) : revise B (revise B f) = f := by
  funext i
  by_cases h : i ∈ B <;> simp [revise,h]

theorem same_graph (D : DGraph V E) (B : Finset E) :
    (D.reverseEdges B).underlying = D.underlying := by
  apply UGraph.ext
  funext i
  by_cases h : i ∈ B <;> simp [underlying,reverseEdges,tail,head,h,Sym2.eq_swap]

variable [Fintype E]

theorem IntegerFlow.reverse (h : D.IntegerFlow f) (B : Finset E) :
    (D.reverseEdges B).IntegerFlow (revise B f) := by
  simpa only [IntegerFlow,revise,Int.cast_ite,Int.cast_neg,reverseWeight] using
    D.reverse_edges_cycle B h

theorem KFlow.reverse (h : D.KFlow k f) (B : Finset E) :
    (D.reverseEdges B).KFlow k (revise B f) := by
  refine ⟨h.1.reverse B,fun i => ?_⟩
  by_cases t : i ∈ B <;> simpa [revise,t] using h.2 i

theorem NZFlow.reverse (h : D.NZFlow k f) (B : Finset E) :
    (D.reverseEdges B).NZFlow k (revise B f) := by
  refine ⟨h.1.reverse B,fun i => ?_⟩
  by_cases t : i ∈ B <;> simpa [revise,t] using h.2 i

theorem NZFlow.positive (h : D.NZFlow k f) :
    (D.reverseEdges (univ.filter fun i => f i < 0)).PositiveFlow k (fun i => |f i|) := by
  let B := univ.filter fun i => f i < 0
  have r : (fun i => |f i|) = revise B f := by
    funext i
    by_cases j : f i < 0
    · simp [revise,B,j,abs_of_neg j]
    simp [revise,B,j,abs_of_nonneg (le_of_not_gt j)]
  exact ⟨r.symm ▸ h.1.reverse B,fun i => abs_pos.mpr (h.2 i)⟩

omit [DecidableEq E] in
theorem KFlow.change (h : D.KFlow k f) (d : H.underlying = D.underlying) :
    ∃ g, H.KFlow k g ∧ ∀ i, |g i| = |f i| := by
  classical
  obtain ⟨B,rfl⟩ := D.reorientation H d
  exact ⟨_,h.reverse B,fun i => by by_cases t : i ∈ B <;> simp [revise,t]⟩

omit [DecidableEq E] in
theorem NZFlow.change (h : D.NZFlow k f) (d : H.underlying = D.underlying) :
    ∃ g, H.NZFlow k g := by
  classical
  obtain ⟨B,rfl⟩ := D.reorientation H d
  exact ⟨_,h.reverse B⟩

end DGraph

namespace UGraph

variable [Fintype E]

theorem IsOrientation.flow_iff (o : G.IsOrientation D) : G.HasKFlow k ↔ ∃ f, D.KFlow k f := by
  refine ⟨?_,fun h => ⟨D,o,h⟩⟩
  rintro ⟨H,a,f,b⟩
  obtain ⟨g,m,_⟩ := b.change (H := D) (Eq.trans o (Eq.symm a))
  exact ⟨g,m⟩

theorem IsOrientation.nz_iff (o : G.IsOrientation D) : G.HasNZFlow k ↔ ∃ f, D.NZFlow k f := by
  refine ⟨?_,fun h => ⟨D,o,h⟩⟩
  rintro ⟨H,a,f,b⟩
  exact b.change (Eq.trans o (Eq.symm a))

theorem nz_iff_positive : G.HasNZFlow k ↔ G.HasPositiveFlow k := by
  constructor
  · rintro ⟨D,rfl,f,h⟩
    exact ⟨_,D.same_graph _,_,h.positive⟩
  rintro ⟨D,o,f,h⟩
  exact ⟨D,o,f,h.nz⟩

theorem two_iff_even [Fintype V] [DecidableEq V] : G.HasNZFlow 2 ↔ G.EvenGraph := by
  let o := G.orient_valid (fun _ => false)
  rw [o.nz_iff,DGraph.two_iff,show (G.orient _).underlying = G from o]

theorem two_iff_even_no_bridge [Fintype V] [DecidableEq V] :
    G.HasNZFlow 2 ↔ (∀ e, ¬G.Bridge e) ∧ G.EvenGraph :=
  ⟨fun h => ⟨h.no_bridge,two_iff_even.mp h⟩,fun h => two_iff_even.mpr h.2⟩

end UGraph

end
end Xu
