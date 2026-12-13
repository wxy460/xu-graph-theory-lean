import XuGraph.Chapter06.TotalComplete

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

theorem biclique_total (V : Type*) [Nonempty V] [Fintype V] :
    (biclique V).chiTotal = Fintype.card V + 2 := by
  let G := biclique V
  have a := biclique_regular V
  have b := biclique_coloring V
  have d : G.chiEdge = Fintype.card V := b.edge_koenig.trans (G.regular_max a)
  refine le_antisymm (b.total.trans (Nat.add_le_add_right d.le 2)) ?_
  by_contra! h
  obtain ⟨u,c,p⟩ := (Loopless.total_le (G := G) (biclique_simple V).1).mp
    (show G.chiTotal ≤ Fintype.card V + 1 by unfold G;omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  have r (y : V) : ∃ w, c (w,y) = u (.inl x) := by
    have t : G.Adj (.inl x) (.inr y) := ⟨(x,y),rfl⟩
    obtain ⟨⟨w,z⟩,e,f⟩ := p.full (congrArg Nat.succ (a (.inr y))) (p.vertex _ _ t).symm
    have g : y = z := by simpa [Inc,G,biclique,completeBipartite] using e
    exact ⟨w,g.symm ▸ f⟩
  choose w q using r
  have j : Function.Injective w := by
    intro y z e
    have m : (w y,y) = (w z,z) := p.edge.incident (.inl (w y))
      (show G.Inc (w y,y) _ by simp [Inc,G,completeBipartite])
      (show G.Inc (w z,z) _ by simp [Inc,G,completeBipartite,e])
      ((q y).trans (q z).symm)
    exact congrArg Prod.snd m
  obtain ⟨y,g⟩ := Finite.surjective_of_injective j x
  exact p.apart (e:=(w y,y)) (x:=.inl x) (by simp [Inc,G,completeBipartite,g]) (q y)

theorem k33_total : (biclique (Fin 3)).chiTotal = 5 := by simp [biclique_total]

variable [Fintype V] [Fintype E] [DecidableEq V]

def TotalConjecture (G : UGraph V E) := G.Simple → G.chiTotal ≤ G.maxDegree + 2

def TotalIndexBound (G : UGraph V E) := G.chiTotal ≤ G.chiEdge + 2

theorem TotalConjecture.index (h : G.TotalConjecture) (s : G.Simple) : G.TotalIndexBound :=
  (h s).trans (Nat.add_le_add_right (vizing s).1 2)

theorem ClassOne.total_iff (a : G.ClassOne) : G.TotalIndexBound ↔ G.TotalConjecture :=
  ⟨fun h _ => by unfold TotalIndexBound at h; rwa [a.2] at h,fun h => h.index a.1⟩

theorem ClassTwo.total_iff (a : G.ClassTwo) : G.TotalIndexBound ↔ G.chiTotal ≤ G.maxDegree + 3 := by
  rw [TotalIndexBound,a.2]

theorem Bipartite.total_max (b : G.Bipartite) : G.chiTotal ≤ G.maxDegree + 2 :=
  b.total.trans (Nat.add_le_add_right b.edge_koenig.le 2)

end Xu.UGraph
