import XuGraph.Chapter06.ColorFan

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

noncomputable def outsideSwap (c : E → Fin k) (i j : Fin k) (T : Set E) : E → Fin k :=
  Equiv.swap i j ∘ switchColors c i j T

theorem BiTrail.outside (w : Whole G (twoEdgeColors S c i j) p) (m : e ∈ S) (v : G.Inc e x) :
    outsideSwap c i j p.edgeSupport e =
      if x ∈ p.vertices then c e else Equiv.swap i j (c e) := by
  rw [outsideSwap,Function.comp_apply,local_switch w m v]
  split
  · exact Equiv.swap_apply_self ..
  rfl

theorem BiTrail.omitted (w : Whole G (twoEdgeColors S c i j) p) {r : Fin k}
    (m : G.Missing S c x r) : G.Missing S (outsideSwap c i j p.edgeSupport) x
      (if x ∈ p.vertices then r else Equiv.swap i j r) := by
  intro f t u
  rw [outside w t u]
  split
  · exact m t u
  exact (Equiv.swap i j).injective.ne (m t u)

theorem EdgeObstacle.retain (o : G.EdgeObstacle S e c x y)
    (m : G.Missing (S \ {e}) c x i) (s : G.FanReach S e c x y v)
    (w : Whole G (twoEdgeColors (S \ {e}) c i j) p) (a : x ∈ p.vertices) :
    G.FanReach S e (outsideSwap c i j p.edgeSupport) x y v ∧
      G.EdgeObstacle S e (outsideSwap c i j p.edgeSupport) x y := by
  have b := BiTrail.exchange w o.proper
  have t : G.EdgeObstacle S e (outsideSwap c i j p.edgeSupport) x y :=
    ⟨o.loops,o.edge,o.ends,fun _ f _ g _ u v r => b f g u v ((Equiv.swap i j).injective r),o.stuck⟩
  refine ⟨t.preserve s m ?_ ?_ ?_,t⟩
  · simpa only [if_pos a] using BiTrail.omitted w m
  · intro f i u
    exact (BiTrail.outside w i u).trans (if_pos a)
  intro z h u n
  have g := BiTrail.omitted w u
  by_cases q : z ∈ p.vertices
  · rw [if_pos q] at g
    exact .inl g
  rw [if_neg q] at g
  by_cases d : h = j
  · rw [d,Equiv.swap_apply_right] at g
    exact .inr g
  rw [Equiv.swap_apply_of_ne_of_ne n d] at g
  exact .inl g

theorem EdgeObstacle.inside (o : G.EdgeObstacle S e c x y)
    (m : G.Missing (S \ {e}) c x i) (s : G.FanReach S e c x y v)
    (n : G.Missing (S \ {e}) c v j)
    (w : Whole G (twoEdgeColors (S \ {e}) c i j) p) (a : x ∈ p.vertices) : v ∈ p.vertices := by
  by_contra d
  obtain ⟨q,r⟩ := o.retain m s w a
  have u := BiTrail.omitted w m
  have t := BiTrail.omitted w n
  rw [if_pos a] at u
  rw [if_neg d,Equiv.swap_apply_right] at t
  exact r.disjoint_center q u t

theorem EdgeObstacle.disjoint_leaves [Finite E] (o : G.EdgeObstacle S e c x y)
    (m : G.Missing (S \ {e}) c x i) (s : G.FanReach S e c x y u)
    (t : G.FanReach S e c x y v) (n : G.Missing (S \ {e}) c u j)
    (b : G.Missing (S \ {e}) c v j) : u = v := by
  have d : i ≠ j := by rintro rfl; exact o.disjoint_center s m n
  obtain ⟨a,b',p,k,w⟩ := (o.proper.thin d).through o.loops x
  have g := BiTrail.endpoint o.loops o.proper w k (.inl m)
  have h := BiTrail.endpoint o.loops o.proper w (o.inside m s n w k) (.inr n)
  have r := BiTrail.endpoint o.loops o.proper w (o.inside m t b w k) (.inr b)
  have p := o.outside s
  have q := o.outside t
  grind

end Xu.UGraph
