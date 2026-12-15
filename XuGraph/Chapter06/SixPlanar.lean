import XuGraph.Chapter06.SixLow

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Six

theorem average (h : G.EdgeTight 6) : 12*G.busy.card ≤ 5*G.size := by
  have a (x : V) : (if x ∈ G.busy then 24 else 0) + ∑ y ∈ G.near x, send G x y ≤
      5 * G.degree x + ∑ y ∈ G.near x, send G y x := by
    by_cases m : x ∈ G.busy
    · rw [if_pos m]
      exact balance h x m
    have e : G.near x = ∅ := eq_empty_of_forall_notMem fun y t =>
      m (mem_busy.mpr ⟨y,mem_near.mp t⟩)
    simp [e,m]
  have r := sum_le_sum (s := univ) fun x _ => a x
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,G.handshaking,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,G.reverse_sum (send G)] at r
  omega

theorem many_doubled (h : G.EdgeTight 6) (p : G.Planar) : 24 ≤ G.doubled.card := by
  have n := simple_support_bound h.simple
  rw [h.attained] at n
  have e := p.doubled_bound h.simple (by omega)
  have b := average h
  omega

end Six

theorem ClassTwo.twenty_four (h : G.ClassTwo) (p : G.Planar) (d : G.maxDegree = 6) :
    24 ≤ G.doubled.card := by
  obtain ⟨S,_,b⟩ := h.tight
  rw [d] at b
  exact (Six.many_doubled b (p.onEdges S)).trans (doubled_mono G S)

theorem Planar.six_few (p : G.Planar) (s : G.Simple) (d : G.maxDegree = 6)
    (b : G.doubled.card < 24) : G.ClassOne :=
  s.classify.resolve_right fun h => b.not_ge (h.twenty_four p d)

theorem Planar.six_separate (p : G.Planar) (s : G.Simple) (d : G.maxDegree = 6)
    (b : ∀ x y, G.Adj x y → G.AtMostTriangle x y) : G.ClassOne := by
  have z : G.doubled = ∅ := by
    refine eq_empty_of_forall_notMem fun e m => ?_
    obtain ⟨x,y,q,n⟩ := mem_doubled.mp m
    exact n (b x y ⟨e,q⟩)
  exact p.six_few s d (by simp [z])

def PlanarSixQuestion (G : UGraph V E) :=
  G.Simple → G.Planar → G.maxDegree = 6 → G.ClassOne

theorem planar_six_iff :
    G.PlanarSixQuestion ↔ ¬(G.Planar ∧ G.maxDegree = 6 ∧ G.ClassTwo) := by
  constructor
  · rintro h ⟨p,d,s,c⟩
    have := (h s p d).2
    omega
  exact fun h s p d => s.classify.resolve_right fun c => h ⟨p,d,c⟩

end Xu.UGraph
