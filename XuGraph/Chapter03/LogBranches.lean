import XuGraph.Chapter03.LineSeparation
import XuGraph.Chapter03.FaceIndices

namespace Xu
open Set PlaneLog
open Complex (exp log)
open scoped Real
noncomputable section

namespace PlaneLog

def leftBranch (z : ℂ) := log (-z) - π * Complex.I

theorem exp_left {z : ℂ} (n : z ≠ 0) : exp (leftBranch z) = z := by
  rw [leftBranch,Complex.exp_sub,Complex.exp_pi_mul_I,Complex.exp_log (neg_ne_zero.mpr n)]
  simp

theorem good_half {z : ℂ} (h : 0 ≤ z.re) (n : z ≠ 0) : z ∈ Complex.slitPlane := by
  rcases h.eq_or_lt with e | p
  · exact Or.inr fun q => n (Complex.ext e.symm q)
  exact Or.inl p

theorem branch_jump {z : ℂ} (e : z.re = 0) (n : z ≠ 0) :
    log z - leftBranch z = if 0 ≤ z.im then period else 0 := by
  have i : z.im ≠ 0 := fun t => n (Complex.ext e t)
  have t : z = (z.im : ℂ) * Complex.I := by simpa [e] using (Complex.re_add_im z).symm
  rw [leftBranch]
  rcases lt_or_gt_of_ne i with neg|pos
  · have l : -z = ((-z.im : ℝ) : ℂ) * Complex.I := by rw [Complex.ofReal_neg,neg_mul,← t]
    have r : z = ((-z.im : ℝ) : ℂ) * (-Complex.I) := by rw [mul_neg,← l,neg_neg]
    rw [if_neg neg.not_ge,congrArg log l,congrArg log r,
      Complex.log_ofReal_mul (neg_pos.mpr neg) Complex.I_ne_zero,
      Complex.log_ofReal_mul (neg_pos.mpr neg) (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_I,Complex.log_neg_I]
    ring
  have l : -z = (z.im : ℂ) * (-Complex.I) := by rw [mul_neg,← t]
  rw [if_pos pos.le,congrArg log l,congrArg log t,
    Complex.log_ofReal_mul pos Complex.I_ne_zero,
    Complex.log_ofReal_mul pos (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_I,Complex.log_neg_I,period]
  ring

def sectionAt (h : ℂ → ℂ) (K : Set ℂ) :=
  (fun z => (h z).im) '' (K ∩ {z | (h z).re = 0})

theorem section_compact {h : ℂ → ℂ} (c : Continuous h) {K : Set ℂ} (k : IsCompact K) :
    IsCompact (sectionAt h K) :=
  (k.inter_right (isClosed_eq (Complex.continuous_re.comp c) continuous_const)).image
    (Complex.continuous_im.comp c)

theorem section_union (h : ℂ → ℂ) (A B : Set ℂ) :
    sectionAt h (A ∪ B) = sectionAt h A ∪ sectionAt h B := by
  rw [sectionAt,union_inter_distrib_right,image_union];rfl

end PlaneLog

namespace UGraph.Representation

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

def JumpData (h : ℂ → ℂ) (y : ℝ → ℂ) :=
  ∃ (f : ℂ → ℂ) (a : E → ℤ) (l r : ℂ → ℂ),
    R.LogLift f a ∧ R.edgeClass a ∈ R.faceSpan ∧
    ContinuousOn l (R.carrier ∩ {z | (h z).re ≤ 0}) ∧
    ContinuousOn r (R.carrier ∩ {z | 0 ≤ (h z).re}) ∧
    (∀ z ∈ R.carrier, exp (l z) = f z ∧ exp (r z) = f z) ∧
    ∀ z ∈ R.carrier, (h z).re = 0 → r z - l z = y (h z).im

theorem no_jump (h : ℂ → ℂ) : R.JumpData h 0 := by
  refine ⟨fun _ => 1,0,fun _ => 0,fun _ => 0,R.lift_zero (constant one_ne_zero),
    ?_,continuousOn_const,continuousOn_const,?_,?_⟩
  · have z := (R.lift_zero (constant (K := R.carrier) (a := 1) one_ne_zero)).class_vanish
      (constant one_ne_zero)
    rw [z];exact R.faceSpan.zero_mem
  · simp
  simp

variable {R} {h : ℂ → ℂ} {u v : ℝ → ℂ}

theorem JumpData.add (a : R.JumpData h u) (b : R.JumpData h v) : R.JumpData h (u+v) := by
  obtain ⟨f,i,l,r,s,p,c,d,e,k⟩ := a
  obtain ⟨g,j,m,n,t,q,w,x,y,z⟩ := b
  refine ⟨_,_,fun x => l x + m x,fun x => r x + n x,s.mul t,
    (R.class_add _ _).symm ▸ R.faceSpan.add_mem p q,c.add w,d.add x,fun x hx => ?_,fun x hx a => ?_⟩
  · simp only [Complex.exp_add,(e x hx).1,(e x hx).2,(y x hx).1,(y x hx).2,and_self]
  rw [Pi.add_apply,← k _ hx a,← z _ hx a];ring

theorem JumpData.sub (a : R.JumpData h u) (b : R.JumpData h v) : R.JumpData h (u-v) := by
  obtain ⟨f,i,l,r,s,p,c,d,e,k⟩ := a
  obtain ⟨g,j,m,n,t,q,w,x,y,z⟩ := b
  refine ⟨_,_,fun x => l x - m x,fun x => r x - n x,s.div t,
    (R.class_sub _ _).symm ▸ R.faceSpan.sub_mem p q,c.sub w,d.sub x,fun x hx => ?_,fun x hx a => ?_⟩
  · simp only [Complex.exp_sub,(e x hx).1,(e x hx).2,(y x hx).1,(y x hx).2,and_self]
  rw [Pi.sub_apply,← k _ hx a,← z _ hx a];ring

variable (R) [Finite V] [Finite E]

theorem slit_jump {p d : ℂ} (n : d ≠ 0) (aff : ∀ z, h z = (z-p) * d) {t : ℝ}
    (miss : t ∉ sectionAt h R.carrier) : R.JumpData h (jump t) := by
  let a := p + t * Complex.I / d
  let f z := h z - t * Complex.I
  have val (z) : f z = puncture a z * d := by
    dsimp [f,puncture,a]
    rw [aff];field_simp;ring
  have out : a ∉ R.carrier := by
    intro m
    have e : h a = t * Complex.I := by rw [aff];dsimp [a];field_simp;ring
    exact miss ⟨a,⟨m,by simp [e]⟩,by simp [e]⟩
  have nz (z) (m : z ∈ R.carrier) : f z ≠ 0 := by
    rw [val];exact mul_ne_zero (puncture_ne m out) n
  have c : Continuous f := by rw [funext val];exact (puncture_continuous a).mul continuous_const
  have re (z) : (f z).re = (h z).re := by simp [f]
  have l : R.LogLift f (R.charge out) := by
    have e := (R.charge_lift out).mul (R.lift_zero (constant n))
    rw [add_zero] at e
    rwa [funext val]
  refine ⟨f,_,leftBranch ∘ f,log ∘ f,l,R.index_mem out,?_,?_,?_,?_⟩
  · exact ((c.neg.continuousOn).clog fun z m => good_half
      (by rw [Complex.neg_re,re,neg_nonneg];exact m.2) (neg_ne_zero.mpr (nz z m.1))).sub
        continuousOn_const
  · exact c.continuousOn.clog fun z m => good_half (by rw [re];exact m.2) (nz z m.1)
  · exact fun z m => ⟨exp_left (nz z m),Complex.exp_log (nz z m)⟩
  intro z m e
  simp only [Function.comp_apply,branch_jump ((re z).trans e) (nz z m),jump,f,
    Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,sub_nonneg]

end UGraph.Representation
end
end Xu
