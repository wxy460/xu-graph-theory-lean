import XuGraph.Chapter04.ShortestAugment

namespace Xu.CapacityNetwork
open Finset
open scoped Classical
variable {V E : Type*} (N : CapacityNetwork V E) {f : E → ℝ} {p : N.Route}
  {d : V → ℕ} {a : E × Bool}

def opposite (a : E × Bool) := (a.1,!a.2)

theorem opposite_tail (a : E × Bool) :
    N.graph.paired.tail (opposite a) = N.graph.paired.head a := by
  rcases a with ⟨e,_|_⟩ <;> rfl

theorem opposite_head (a : E × Bool) :
    N.graph.paired.head (opposite a) = N.graph.paired.tail a := by
  rcases a with ⟨e,_|_⟩ <;> rfl

theorem residual_after (f : E → ℝ) (p : N.Route) (a : E × Bool) :
    N.residual (N.augment f p) a =
      N.residual f a - (if a ∈ p.edges then N.bottleneck f p else 0) +
        (if opposite a ∈ p.edges then N.bottleneck f p else 0) := by
  rcases a with ⟨e,_|_⟩ <;> simp [residual,augment,adjust,opposite] <;> ring

theorem reverse_absent (t : N.graph.SignedPath p) (m : a ∈ p.edges) :
    opposite a ∉ p.edges := by
  intro n
  have q := List.inj_on_of_nodup_map t.1 m n (show a.1 = (opposite a).1 from rfl)
  rcases a with ⟨e,_|_⟩ <;> simp [opposite] at q

theorem new_residual (s : N.Augmenting f p) (i : 0 < N.residual (N.augment f p) a) :
    0 < N.residual f a ∨ opposite a ∈ p.edges := by
  by_cases l : opposite a ∈ p.edges
  · exact .inr l
  rw [N.residual_after,if_neg l,add_zero] at i
  left
  split at i
  · rename_i m
    exact s.2 a m
  simpa using i

theorem bottleneck_saturated (s : N.Augmenting f p) (i : a ∈ p.edges)
    (t : N.residual f a = N.bottleneck f p) : N.residual (N.augment f p) a = 0 := by
  have k := N.reverse_absent (N.graph.signed_simple p s.1) i
  rw [N.residual_after,if_pos i,if_neg k,t,sub_self,add_zero]

theorem levels_step (s : N.Augmenting f p) (h : N.Levels f d) {k : ℕ}
    (near : p.length ≤ d N.sink + k) (m : a ∈ p.edges) :
    d (N.graph.paired.tail a) + 1 ≤ d (N.graph.paired.head a) + k :=
  N.graph.paired.potential_step p (fun e i => h.2 e (s.2 e i))
    (by rw [h.1,zero_add];exact near) _ m

theorem levels_opposite (s : N.Augmenting f p) (h : N.Levels f d)
    (near : p.length ≤ d N.sink + 1) (m : opposite a ∈ p.edges) :
    d (N.graph.paired.head a) ≤ d (N.graph.paired.tail a) := by
  have r := N.levels_step s h near m
  rw [N.opposite_head,N.opposite_tail] at r
  exact Nat.le_of_succ_le_succ r

theorem levels_remain (s : N.Augmenting f p) (h : N.Levels f d)
    (near : p.length ≤ d N.sink + 1) : N.Levels (N.augment f p) d := by
  refine ⟨h.1,fun e i => ?_⟩
  rcases N.new_residual s i with j|j
  · exact h.2 _ j
  exact le_trans (N.levels_opposite s h near j) (Nat.le_succ _)

theorem shortest_nondecreasing [Fintype V] [Fintype E] (s : N.Shortest f p)
    {q : N.Route} (i : N.Incrementing (N.augment f p) q) : p.length ≤ q.length := by
  obtain ⟨d,h,t⟩ := N.shortest_potential s
  exact t.ge.trans (N.levels_lower (N.levels_remain s.1 h (by omega)) i)

end Xu.CapacityNetwork
