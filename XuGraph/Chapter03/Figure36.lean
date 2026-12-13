import XuGraph.Chapter03.Fary
import XuGraph.Chapter03.GridHull

namespace Xu.Figure36
open UGraph Grid
set_option maxHeartbeats 1200000

abbrev G := graph fig34E
noncomputable abbrev R := drawing fig34OK
def outer : Finset (Fin 9) := {0,1,4}

theorem interior : ¬R.touches R.exterior 3 := by
  have sub : (outer : Set (Fin 9)) ⊆ R.boundary R.exterior := by
    have h : ∀ i ∈ outer, Hull fig34E fig34P i := by decide +kernel
    exact fun _ i => hull_edge fig34OK (h _ i)
  have t := Set.eq_of_subset_of_ncard_le sub (by
    rw [(R.maximal_triangles fig34Maximal (by decide) _).2.1,Set.ncard_coe_finset];decide)
  intro i
  obtain ⟨e,k,l⟩ := R.edge_at_touch i (show (3 : Fin 5) ≠ 4 by decide)
    (show G.Adj 3 4 from ⟨8,rfl⟩)
  rw [← t] at k
  have m : ∀ d ∈ outer, ¬G.Inc d 3 := by unfold Inc;decide +kernel
  exact m e k l

def target : Fin 4 → Fin 5 := ![0,1,2,4]
def merge (t : Fin 4) : Fin 5 → Fin 4 := ![0,1,2,t,3]
def shared (t : Fin 4) : List (Fin 5) :=
  (List.finRange 5).filter fun i =>
    decide ((∃ e, G.ends e = s(3,i)) ∧ (∃ e, G.ends e = s(target t,i)))

theorem choice :
    (∀ v, G.Adj 3 v ↔ ∃ t, v = target t) ∧
    (∀ t, merge t 3 = merge t (target t)) ∧
    (∀ t u, merge t (target u) = u) ∧
    shared 0 = [1,2,4] ∧ shared 1 = [0,2,4] ∧ shared 2 = [0,1] ∧ shared 3 = [0,1] := by
  unfold Adj
  decide +kernel

def five : Fin 5 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3)]
def six : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def pos (i : Fin 4) : Point := fig34P (target i)

theorem five_ok : test five pos := by decide +kernel
theorem six_ok : test six pos := by decide +kernel

def Result {m : ℕ} (t : Fin 4) (A : Fin m → Fin 4 × Fin 4) :=
  ∀ u v, (graph A).Adj u v ↔ u ≠ v ∧ ∃ e, (G.ends e).map (merge t) = s(u,v)

theorem results : Result 0 five ∧ Result 1 five ∧ Result 2 six ∧ Result 3 six := by
  unfold Result Adj
  decide +kernel

theorem count :
    (graph six).MaximalPlanar ∧ (graph six).size + 3 = G.size ∧
    (graph five).Simple ∧ (graph five).StraightPlanar ∧ (graph five).size + 4 = G.size ∧
    ¬(graph five).MaximalPlanar := by
  refine ⟨maximal_of_size (simple six_ok) (straight six_ok).planar (by decide) (by decide),
    by decide,simple five_ok,straight five_ok,by decide,?_⟩
  intro m
  exact (by decide : (graph five).size + 6 ≠ 3 * (graph five).order) (m.edges (by decide))

end Xu.Figure36
