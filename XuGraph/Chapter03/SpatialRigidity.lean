import XuGraph.Chapter03.SpatialRatio

namespace Xu.Space.Frame
open Equiv
noncomputable section
variable {I J : Type*} {h k : ℕ} {S : FlagCount.Trio I h k} {T : FlagCount.Trio J h k}
  (r : Frame S) (s : Frame T)

theorem face_ratio (i : I) : Ratio h (4*r.C) := by
  apply ratio_of_rotation r.X r.U r.N _ _ S.face r.C r.D r.positive.2.2 i
    ((comm _ _).trans (r.xu _)) (r.normU _) (r.un _) (r.x_bound i)
  · intro j
    rw [Perm.mul_apply,r.changeX,(r.atX _).2.1,(r.atU _).1]
  · intro j
    rw [Perm.mul_apply,(r.atX _).2.1,r.changeU]
  intro j
  rw [Perm.mul_apply,(r.atX _).2.2,(r.atU _).2.2]

theorem vertex_ratio (i : I) : Ratio k (4*r.D) := by
  have a : (S.s 2 * S.s 1)^k = 1 := by
    have m : S.s 2 * S.s 1 = (S.s 1 * S.s 2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      ext z
      simp only [Perm.mul_apply,S.twice,Perm.one_apply]
    rw [m,inv_pow,S.corner,inv_one]
  apply ratio_of_rotation r.N r.U r.X _ _ a r.D r.C (by linarith [r.positive.2.2]) i
    (r.un _) (r.normU _) ((comm _ _).trans (r.xu _)) (r.n_bound i)
  · intro j
    rw [Perm.mul_apply,r.changeN,(r.atN _).2.1,(r.atU _).2.2]
  · intro j
    rw [Perm.mul_apply,(r.atN _).2.1,r.changeU,add_comm]
  intro j
  rw [Perm.mul_apply,(r.atN _).1,(r.atU _).1]

theorem parameters (i : I) (j : J) (u : 3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5) :
    r.C = s.C ∧ r.D = s.D ∧ r.A = s.A ∧ r.B = s.B := by
  have x : r.C = s.C := by
    linarith [(r.face_ratio i).unique (s.face_ratio j) u.1 u.2.1]
  have y : r.D = s.D := by
    linarith [(r.vertex_ratio i).unique (s.vertex_ratio j) u.2.2.1 u.2.2.2]
  have t := s.relations
  rw [← x,← y] at t
  exact ⟨x,y,mul_left_cancel₀ r.positive.1.ne' (by linarith [t.1,r.relations.1]),
    mul_left_cancel₀ r.positive.2.1.ne' (by linarith [t.2,r.relations.2])⟩

theorem rigidity (g : I → J) (m : ∀ n i, g (S.s n i) = T.s n (g i))
    (u : 3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5) (a : I) (f : S.From a) (b : I) :
    dot (r.X a) (r.X b) = dot (s.X (g a)) (s.X (g b)) := by
  obtain ⟨x,y,p,_⟩ := r.parameters s a (g a) u
  let P := fun i => dot (r.X a) (r.X i) = dot (s.X (g a)) (s.X (g i)) ∧
    dot (r.X a) (r.U i) = dot (s.X (g a)) (s.U (g i)) ∧
    dot (r.X a) (r.N i) = dot (s.X (g a)) (s.N (g i))
  have start : P a := ⟨(r.normX _).trans (p.trans (s.normX _).symm),
    (r.xu _).trans (s.xu _).symm,(r.xn _).trans (s.xn _).symm⟩
  have step (n : Fin 3) (i) (t : P i) : P (S.s n i) := by
    unfold P
    rw [m]
    obtain ⟨a,b,c⟩ := t
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl|rfl|rfl
    · simp only [r.changeX,s.changeX,(r.atX i).2.1,(s.atX (g i)).2.1,(r.atX i).2.2,
        (s.atX (g i)).2.2,subR,scaleR,a,b,c,and_self]
    · simp only [r.changeU,s.changeU,(r.atU i).1,(s.atU (g i)).1,(r.atU i).2.2,
        (s.atU (g i)).2.2,subR,scaleR,addR,a,b,c,x,y,and_self]
    simp only [r.changeN,s.changeN,(r.atN i).1,(s.atN (g i)).1,(r.atN i).2.1,
      (s.atN (g i)).2.1,subR,scaleR,a,b,c,and_self]
  exact (f P start step b).1

end
end Xu.Space.Frame
