import XuGraph.Chapter03.PlaneSubgraph
import XuGraph.Chapter03.Layers

namespace Xu.UGraph
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F}

def Complements (G : UGraph V E) (H : UGraph V F) :=
  G.Simple ∧ H.Simple ∧ ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬G.Adj x y

theorem Complements.complete (c : G.Complements H) : (G.overlay H).Complete := by
  have u (e : E) (a : F) (q : G.ends e = H.ends a) : False := by
    let b := (G.ends e).out
    have h : G.ends e = s(b.1,b.2) := (G.ends e).out_eq.symm
    exact ((c.2.2 _ _).mp ⟨a,q.symm.trans h⟩).2 ⟨e,h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (e|a)
    · exact c.1.1 e
    exact c.2.1.1 a
  · rintro (e|a) (f|b) eq
    · exact congrArg Sum.inl (c.1.2 eq)
    · exact (u e b eq).elim
    · exact (u f a eq.symm).elim
    exact congrArg Sum.inr (c.2.1.2 eq)
  intro x y n
  by_cases g : G.Adj x y
  · obtain ⟨e,k⟩ := g
    exact ⟨.inl e,k⟩
  obtain ⟨a,k⟩ := (c.2.2 x y).mpr ⟨n,g⟩
  exact ⟨.inr a,k⟩

theorem Complements.nonplanar [Fintype V] [Fintype E] [Fintype F]
    (c : G.Complements H) (p : G.Planar) (n : 11 ≤ G.order) : H.Nonplanar := by
  intro q
  have b := p.edges c.1 (by omega)
  have d : H.size + 6 ≤ 3 * G.order := q.edges c.2.1 (show 3 ≤ G.order by omega)
  have r := complete_edge_number c.complete
  change 2 * Fintype.card (E ⊕ F) = G.order * (G.order - 1) at r
  rw [Fintype.card_sum] at r
  unfold size at b d
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le n
  rw [t] at b d r
  rw [show 11 + k - 1 = 10 + k by omega] at r
  nlinarith

end Xu.UGraph

namespace Xu.Grid
open UGraph

theorem planar_pair :
    (graph primalE).Complements (graph otherLayerE) ∧ (graph primalE).StraightPlanar ∧
      (graph otherLayerE).StraightPlanar := by
  refine ⟨⟨primalPlanar.1,otherLayerPlanar.1,?_⟩,primalPlanar.2,otherLayerPlanar.2⟩
  unfold Adj
  decide +kernel

end Xu.Grid
