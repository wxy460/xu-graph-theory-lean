import XuGraph.Chapter05.CycleCover
import XuGraph.Chapter05.CoverFacts

namespace Xu.Figure57
open UGraph

def edges : Fin 9 → Fin 8 × Fin 8 := ![(0,1),(0,2),(1,4),(2,4),(3,4),(4,5),(4,6),(4,7),(6,7)]
def G : UGraph (Fin 8) (Fin 9) := ⟨inferInstance,fun e => s((edges e).1,(edges e).2)⟩
def a : Finset (Fin 8) := {1,2,4,6}
def b : Finset (Fin 8) := {0,4,7}
def c : Finset (Fin 5) := {0,2,4}
def m : Finset (Fin 9) := {0,4,8}

theorem no_loop : G.Loopless := by unfold Loopless Loop;decide +kernel

theorem middle : G.MinimumCover b ∧ G.MaximumMatching m := by
  have v : G.VertexCover b := Hits.cover (by
    simp only [Hits,Finset.mem_coe,Inc]
    decide +kernel) no_loop
  have t : G.Matching m := FreeEdges.matching (by
    simp only [FreeEdges,Finset.mem_coe,Inc]
    decide +kernel) no_loop (by exact ⟨0,by decide⟩)
  exact (optimal_pair t v (by rw [Set.ncard_coe_finset,Set.ncard_coe_finset];decide)).symm

theorem left : G.MinimalCover a ∧ ¬G.MinimumCover a := by
  have h : G.VertexCover a := Hits.cover (by
    simp only [Hits,Finset.mem_coe,Inc]
    decide +kernel) no_loop
  constructor
  · apply (minimal_cover_iff h).mpr
    have v : ∀ x ∈ a, ∃ e, ∀ y ∈ a, G.Inc e y → y = x := by unfold Inc;decide +kernel
    intro x i k
    obtain ⟨e,t⟩ := v x i
    obtain ⟨y,j,u⟩ := k.2.2.2 e
    exact j.2 (t y j.1 u)
  intro l
  have y := l.2 b middle.1.1
  rw [Set.ncard_coe_finset,Set.ncard_coe_finset] at y
  exact (by decide : ¬a.card ≤ b.card) y

theorem right : (cycleGraph 4).MinimumCover c ∧
    (cycleGraph 4).matchNumber = 2 ∧ (cycleGraph 4).coverNumber = 3 := by
  have h : (cycleGraph 4).VertexCover c := Hits.cover (by
    simp only [Hits,Finset.mem_coe,Inc]
    decide +kernel) (rim_loopless (by decide))
  have t := cycle_values (n := 4) (by decide)
  refine ⟨⟨h,fun T a => ?_⟩,t⟩
  rw [Set.ncard_coe_finset,show c.card = 3 by decide,← show (cycleGraph 4).coverNumber = 3 from t.2]
  exact Nat.sInf_le ⟨T,a,rfl⟩

end Xu.Figure57
