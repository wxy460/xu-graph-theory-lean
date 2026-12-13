import XuGraph.Chapter06.BoundaryPaste
import XuGraph.Chapter06.GTMerge

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

namespace MinimumFour
variable [Fintype V] [Fintype E]

theorem maximal (h : G.MinimumFour) : G.MaximalPlanar := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x y n f p
  have l : (G.diagonal n).Loopless := by
    let i := Fintype.equivFin {w : V // w ≠ y}
    apply Proper.loopless (c := i)
    intro u v a q
    obtain ⟨r,s,m,rfl,rfl⟩ := (diagonal_adj n _ _).mp a
    rcases identify_pair n (i.injective q) with t|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact distinct_adj h.1 m t
    · exact f m
    exact f (G.adj_symm m)
  have sm : (G.diagonal n).order < G.order :=
    Fintype.card_subtype_lt (p := (· ≠ y)) (x := y) (fun j => j rfl)
  have plan : (G.diagonal n).Planar := Planar.contract p n (e := none) rfl
  have k := (criterion.mp h).2.2.2 _ sm l plan
  obtain ⟨c,a⟩ := l.chi_le.mp k
  exact h.2.2.1 ⟨c ∘ identifyEnds n,fun u v e => a _ _ ((diagonal_adj n _ _).mpr
    ⟨u,v,e,rfl,rfl⟩)⟩

theorem exercise (h : G.MinimumFour) (R : G.PlaneGraph) : G.KConnected 5 ∧ Triangulation R :=
  ⟨h.connected_five h.maximal,h.maximal⟩

end MinimumFour

end

end Xu.UGraph
