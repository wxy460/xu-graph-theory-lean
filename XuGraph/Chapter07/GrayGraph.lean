import XuGraph.Chapter07.GrayAction
import XuGraph.Chapter07.FlagReach

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

namespace Gray

theorem connected54 : graph.Connected := by
  have a (v w : Point) (k : Fin 3) (h : onLine w (line v k)) :
      Relation.ReflTransGen graph.Adj (inl v) (inl w) :=
    (Relation.ReflTransGen.single ((lr onLine v (line v k)).mpr ⟨rfl,rfl⟩)).tail
      ((rl onLine _ _).mpr h)
  have b (l : Line) : ∃ v, onLine v l := by revert l;decide +kernel
  have f (x : Point) (y) : Relation.ReflTransGen graph.Adj (inl x) y := by
    have g (w : Point) : Relation.ReflTransGen graph.Adj (inl x) (inl w) := by
      let u : Point := ![w 0,x 1,x 2]
      let v : Point := ![w 0,w 1,x 2]
      exact (a x u 0 ⟨rfl,rfl⟩).trans ((a u v 1 (by
        simp only [onLine,line,show (1:Fin 3)+2 = 0 by decide,show (1:Fin 3)+1 = 2 by decide]
        exact ⟨rfl,rfl⟩)).trans (a v w 2 (by
        simp only [onLine,line,show (2:Fin 3)+2 = 1 by decide,show (2:Fin 3)+1 = 0 by decide]
        exact ⟨rfl,rfl⟩)))
    rcases y with w|l
    · exact g w
    obtain ⟨w,t⟩ := b l
    exact (g w).tail ((lr _ _ _).mpr t)
  rintro (x|l) y
  · exact f x y
  obtain ⟨x,t⟩ := b l
  exact (f x y).head ((rl _ _ _).mpr t)

theorem point_ball : #{y | Through onLine 0 y} = 19 := by decide +kernel

theorem line_ball : #{y | Through (flip onLine) (0,0,0) y} = 23 := by decide +kernel

theorem figure712_right :
    graph.order = 54 ∧ graph.Simple ∧ graph.Connected ∧ graph.Regular 3 ∧ graph.Semisymmetric := by
  refine ⟨order54,simple _,connected54,regular3,⟨3,regular3⟩,transitive.edge,fun h => ?_⟩
  have t := four_equal (R := onLine) h 0 (0,0,0)
  rw [point_ball,line_ball] at t
  contradiction

end Gray

end Flags

end
end Xu
