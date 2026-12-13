import XuGraph.Chapter06.Vizing

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

variable [Fintype E] [DecidableEq V] [Fintype V]

def MuGraph (G : UGraph V E) (m : ℕ) := G.Loopless ∧ G.maxMultiplicity = m

theorem MuGraph.bound (h : G.MuGraph m) : G.maxDegree ≤ G.chiEdge ∧ G.chiEdge ≤ G.maxDegree + m :=
  h.2 ▸ vizing_multi (G := G) h.1

noncomputable def usedColors (G : UGraph V E) (S : Set E) (c : E → Fin k) (x : V) :=
  ((G.incidentEdges x).filter fun e => e ∈ S).image c

omit [Fintype V] in
theorem used_iff {S : Set E} {i : Fin k} :
    i ∈ G.usedColors S c x ↔ ∃ e ∈ S, G.Inc e x ∧ c e = i := by
  simp [usedColors,incidentEdges]
  grind

omit [Fintype V] in
theorem colors_complement (G : UGraph V E) (S : Set E) (c : E → Fin k) (x : V) :
    G.omittedColors S c x = (G.usedColors S c x)ᶜ := by
  ext i
  simp [used_iff,Missing]

end Xu.UGraph
