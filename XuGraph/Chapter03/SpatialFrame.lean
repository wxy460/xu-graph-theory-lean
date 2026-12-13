import XuGraph.Chapter03.SpatialReflection

namespace Xu.Space
open Equiv
noncomputable section
variable {I : Type*} {h k : ℕ} {S : FlagCount.Trio I h k}

structure Frame (S : FlagCount.Trio I h k) where
  X : I → Vec
  U : I → Vec
  N : I → Vec
  A : ℝ
  B : ℝ
  a : 1 < A
  b : 1 < B
  normX : ∀ i, dot (X i) (X i) = A
  normU : ∀ i, dot (U i) (U i) = 1
  normN : ∀ i, dot (N i) (N i) = B
  xu : ∀ i, dot (X i) (U i) = 1
  xn : ∀ i, dot (X i) (N i) = 1
  un : ∀ i, dot (U i) (N i) = 1
  support : ∀ i j, dot (X i) (N j) ≤ 1
  atX : ∀ i, X (S.s 0 i) ≠ X i ∧ U (S.s 0 i) = U i ∧ N (S.s 0 i) = N i
  atU : ∀ i, X (S.s 1 i) = X i ∧ U (S.s 1 i) ≠ U i ∧ N (S.s 1 i) = N i
  atN : ∀ i, X (S.s 2 i) = X i ∧ U (S.s 2 i) = U i ∧ N (S.s 2 i) ≠ N i

namespace Frame
variable (r : Frame S)

def C := (r.B-1)/(r.A*r.B-1)
def D := (r.A-1)/(r.A*r.B-1)

theorem pos : 0 < r.A*r.B-1 := by nlinarith [r.a,r.b]

theorem relations : r.C * r.A + r.D = 1 ∧ r.C + r.D * r.B = 1 := by
  have m := r.pos.ne'
  unfold C D
  constructor <;> rw [div_mul_eq_mul_div,← add_div,div_eq_iff m] <;> ring

theorem positive : 0 < r.C ∧ 0 < r.D ∧ 0 < 1-r.C-r.D := by
  have t := div_pos (sub_pos.mpr r.b) r.pos
  have u := div_pos (sub_pos.mpr r.a) r.pos
  have d : 0 < r.C := t
  exact ⟨t,u,by nlinarith [r.relations.1,r.a]⟩

theorem changeX (i : I) : r.X (S.s 0 i) = (2:ℝ) • r.U i - r.X i := by
  obtain ⟨d,p,q⟩ := r.atX i
  have m := reflect (a := r.U i) (b := r.N i)
    (by rw [r.normU,one_mul,r.normN];exact r.b.ne') (r.un _) (r.xu _) (r.xn _)
    (by rw [← p,r.xu]) (by rw [← q,r.xn]) ((r.normX _).trans (r.normX _).symm) d 1 0
    (by rw [r.normU];norm_num) (by norm_num)
  simpa using m

theorem changeN (i : I) : r.N (S.s 2 i) = (2:ℝ) • r.U i - r.N i := by
  obtain ⟨p,q,d⟩ := r.atN i
  have m := reflect (a := r.U i) (b := r.X i)
    (by rw [r.normU,one_mul,r.normX];exact r.a.ne') ((comm _ _).trans (r.xu _))
    ((comm _ _).trans (r.un _)) ((comm _ _).trans (r.xn _))
    (by rw [← q,comm,r.un]) (by rw [← p,comm,r.xn]) ((r.normN _).trans (r.normN _).symm) d 1 0
    (by rw [r.normU];norm_num) (by norm_num)
  simpa using m

theorem changeU (i : I) : r.U (S.s 1 i) = (2*r.C) • r.X i + (2*r.D) • r.N i - r.U i := by
  obtain ⟨p,d,q⟩ := r.atU i
  exact reflect (a := r.X i) (b := r.N i)
    (by rw [r.normX,r.normN];exact (sub_pos.mp r.pos).ne') (r.xn _)
    ((comm _ _).trans (r.xu _)) (r.un _)
    (by rw [← p,comm,r.xu]) (by rw [← q,r.un]) ((r.normU _).trans (r.normU _).symm) d r.C r.D
    (by rw [r.normX];exact r.relations.1) (by rw [r.normN];exact r.relations.2)

theorem x_bound (i j : I) : dot (r.U i) (r.X j) ≤ 1 := by
  have p := r.support j (S.s 2 i)
  rw [r.changeN,subR,scaleR,comm (r.X j) (r.U i)] at p
  linarith [r.support j i]

theorem n_bound (i j : I) : dot (r.U i) (r.N j) ≤ 1 := by
  have p := r.support (S.s 0 i) j
  rw [r.changeX,subL,scaleL] at p
  linarith [r.support i j]

end Frame
end
end Xu.Space
