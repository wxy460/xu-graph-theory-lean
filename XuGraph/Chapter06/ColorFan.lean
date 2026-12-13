import XuGraph.Chapter06.EdgeShift

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

structure EdgeObstacle (G : UGraph V E) (S : Set E) (e : E) (c : E → Fin k) (x y : V) : Prop where
  loops : G.Loopless
  edge : e ∈ S
  ends : G.ends e = s(x,y)
  proper : G.EdgeProper (S \ {e}) c
  stuck : ¬∃ d : E → Fin k, G.EdgeProper S d

theorem FanReach.incident (m : e ∈ S) (t : G.ends e = s(x,y)) (r : G.FanReach S e c x y v) :
    ∃ f ∈ S, G.ends f = s(x,v) := by
  cases r with
  | refl => exact ⟨e,m,t⟩
  | tail _ s =>
    obtain ⟨f,w,q,_⟩ := s
    exact ⟨f,w.1,q⟩

theorem FanReach.rotate (l : G.Loopless) (m : e ∈ S) (t : G.ends e = s(x,y))
    (h : G.EdgeProper (S \ {e}) c) (r : G.FanReach S e c x y v) :
    ∃ U : Set V, y ∈ U ∧ v ∈ U ∧ ∀ w ∈ U, G.FanShift S e c x U w := by
  induction r with
  | refl =>
    refine ⟨{y},rfl,rfl,?_⟩
    rintro w (rfl : w = y)
    exact ⟨e,m,t,c,h,fun _ b => b,fun _ b => b,fun _ n => (n rfl).elim⟩
  | @tail u v _ step ih =>
    obtain ⟨U,b,p,i⟩ := ih
    by_cases z : v ∈ U
    · exact ⟨U,b,z,i⟩
    refine ⟨insert v U,mem_insert_of_mem _ b,mem_insert _ _,?_⟩
    intro w a
    rcases a with rfl|a
    · exact (i u p).next l t b p z step
    exact (i _ a).mono (subset_insert ..)

namespace EdgeObstacle

theorem outside (o : G.EdgeObstacle S e c x y) (s : G.FanReach S e c x y v) : x ≠ v := by
  obtain ⟨f,_,t⟩ := s.incident o.edge o.ends
  exact o.loops.ne ⟨f,t⟩

theorem disjoint_center (o : G.EdgeObstacle S e c x y) (s : G.FanReach S e c x y v)
    (m : G.Missing (S \ {e}) c x i) (n : G.Missing (S \ {e}) c v i) : False := by
  obtain ⟨_,_,p,r⟩ := s.rotate o.loops o.edge o.ends o.proper
  obtain ⟨_,_,b,_,t,u,w,_⟩ := r v p
  exact o.stuck ⟨_,t.fill b (u _ m) (w _ n)⟩

theorem expand (o : G.EdgeObstacle S e c x y) (s : G.FanReach S e c x y v)
    (n : G.Missing (S \ {e}) c v i) :
    ∃ f ∈ S \ {e}, ∃ w, G.ends f = s(x,w) ∧ G.FanReach S e c x y w ∧ c f = i ∧ v ≠ w := by
  have a : ¬G.Missing (S \ {e}) c x i := fun m => o.disjoint_center s m n
  unfold Missing at a
  push Not at a
  obtain ⟨f,m,u,q⟩ := a
  obtain ⟨w,b⟩ := Sym2.mem_iff_exists.mp u
  have j : G.FanStep S e c x v w := ⟨f,m,b,by rwa [q]⟩
  refine ⟨f,m,w,b,Relation.ReflTransGen.tail s j,q,?_⟩
  rintro rfl
  exact n m (by simp [Inc,b]) q

theorem preserve (a : G.EdgeObstacle S e d x y)
    (r : G.FanReach S e c x y z) (m : G.Missing (S \ {e}) c x i)
    (n : G.Missing (S \ {e}) d x i)
    (eq : ∀ f ∈ S \ {e}, G.Inc f x → d f = c f)
    (step : ∀ v b, G.Missing (S \ {e}) c v b → b ≠ i →
      G.Missing (S \ {e}) d v b ∨ G.Missing (S \ {e}) d v i) :
    G.FanReach S e d x y z := by
  induction r with
  | refl => exact .refl
  | @tail u v _ b ih =>
    obtain ⟨f,l,p,t⟩ := b
    have q : G.Inc f x := by simp [Inc,p]
    rcases step u _ t (m l q) with z|z
    · exact Relation.ReflTransGen.tail ih ⟨f,l,p,by rwa [eq f l q]⟩
    exact (a.disjoint_center ih n z).elim

end EdgeObstacle

end Xu.UGraph
