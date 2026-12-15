import XuGraph.Chapter06.SevenLarge
import XuGraph.Chapter06.SevenSmall
import XuGraph.Chapter06.SevenMiddle
import XuGraph.Chapter06.TotalPlanar

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Seven

theorem balance (h : G.EdgeTight 7) (x : V) (m : x ∈ G.busy) : Balanced G x := by
  obtain ⟨y,a⟩ := mem_busy.mp m
  have u := h.bounded x
  have v := h.bounded y
  have t := h.sum_degrees a
  rcases show G.degree x = 2 ∨ G.degree x = 3 ∨ G.degree x = 4 ∨ G.degree x = 5 ∨
      G.degree x = 6 ∨ G.degree x = 7 by omega with d|d|d|d|d|d
  · exact two h d
  · exact three h d
  · exact four h d
  · exact five h d
  · exact six h d
  exact seven h d

theorem impossible (h : G.EdgeTight 7) (p : G.Planar) : False := by
  have u := simple_support_bound h.simple
  rw [h.attained] at u
  exact p.no_marks h.simple (by omega) (marks G) (marked_edge G) (oriented h)
    (fun _ _ m => (mem_filter.mp m).2.2) (send G) (balance h)

end Seven

theorem Planar.seven (p : G.Planar) (s : G.Simple) (d : G.maxDegree = 7) : G.ClassOne := by
  apply s.classify.resolve_right
  intro a
  obtain ⟨S,_,h⟩ := a.tight
  rw [d] at h
  exact Seven.impossible h (p.onEdges S)

theorem Planar.at_least_seven (p : G.Planar) (s : G.Simple) (d : 7 ≤ G.maxDegree) : G.ClassOne := by
  by_cases e : G.maxDegree = 7
  · exact p.seven s e
  exact p.eight s (by omega)

theorem Planar.seven_total {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : UGraph V E} (p : G.Planar) (s : G.Simple) (d : 7 ≤ G.maxDegree) :
    G.chiTotal ≤ G.maxDegree + 2 :=
  (p.at_least_seven s d).planar_total p

end Xu.UGraph
