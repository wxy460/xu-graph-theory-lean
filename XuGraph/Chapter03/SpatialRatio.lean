import XuGraph.Chapter03.SpatialFrame

namespace Xu.Space
open Equiv
noncomputable section

def Ratio (n : ℕ) (x : ℝ) :=
  (n = 3 → x = 1) ∧ (n = 4 → x = 2) ∧ (n = 5 → 1 ≤ x ∧ (x-1)*(x-2) = 1)

theorem Ratio.unique {n : ℕ} {x y : ℝ} (a : Ratio n x) (b : Ratio n y)
    (l : 3 ≤ n) (u : n ≤ 5) : x = y := by
  interval_cases n
  · exact (a.1 rfl).trans (b.1 rfl).symm
  · exact (a.2.1 rfl).trans (b.2.1 rfl).symm
  obtain ⟨s,p⟩ := a.2.2 rfl
  obtain ⟨t,q⟩ := b.2.2 rfl
  have z : (x-y)*(x+y-3) = 0 := by linarith
  rcases mul_eq_zero.mp z with h|h
  · exact sub_eq_zero.mp h
  nlinarith

theorem recurrence {n : ℕ} {x : ℝ} (z : ℕ → ℝ) (a : z 0 = 0) (b : z 1 = 1)
    (m : 0 ≤ z 2) (r : ∀ i, z (i+2) = 1+(x-2)*z (i+1)-z i) (c : z n = 0) (d : z (n+1) = 1) :
    Ratio n x := by
  have two : z 2 = x-1 := by have := r 0;norm_num [a,b] at this;linarith
  have three : z 3 = (x-1)*(x-2) := by have := r 1;norm_num [b,two] at this;linarith
  have p (i : ℕ) (w : n = i+1) : z i = 0 := by
    subst n
    have := r i
    rw [c,d] at this
    linarith
  refine ⟨fun w => by linarith [p 2 w],fun w => ?_,fun w => ⟨by linarith,?_⟩⟩
  · have q := r 2
    norm_num at q
    rw [p 3 w,← w,c] at q
    linarith
  have q := r 3
  norm_num at q
  rw [p 4 w,← w,c] at q
  linarith

variable {I : Type*}

theorem ratio_of_rotation (X U N : I → Vec) (t : Perm I) (n : ℕ) (order : t^n = 1)
    (c d : ℝ) (l : 0 < 1-c-d) (i : I) (x : dot (U i) (X i) = 1)
    (u : dot (U i) (U i) = 1) (b : dot (U i) (N i) = 1)
    (s : ∀ j, dot (U i) (X j) ≤ 1)
    (a : ∀ j, X (t j) = (2:ℝ) • U (t j) - X j)
    (f : ∀ j, U (t j) = (2*c) • X j + (2*d) • N j - U j) (g : ∀ j, N (t j) = N j) :
    Ratio n (4*c) := by
  let w (m : ℕ) := (t^m) i
  have step (m : ℕ) : w (m+1) = t (w m) := by simp [w,pow_succ']
  have o (m : ℕ) : N (w m) = N i := by
    induction m with
    | zero => rfl
    | succ m ih => rw [step,g,ih]
  let B := 4*(1-c-d)
  have pos : 0 < B := mul_pos (by norm_num) l
  let z (m : ℕ) := (1-dot (U i) (X (w m))) / B
  have e (m) : z m * B = 1-dot (U i) (X (w m)) := div_mul_cancel₀ _ pos.ne'
  have first : z 1 = 1 := by
    apply mul_right_cancel₀ pos.ne'
    rw [e,step,show w 0 = i from rfl,a,f,subR,scaleR,subR,addR,scaleR,scaleR,x,u,b]
    unfold B
    ring
  have turn : w n = i := by simp [w,order]
  apply recurrence z (by simp [z,w,x]) first (div_nonneg (sub_nonneg.mpr (s _)) pos.le) _
    (by simp [z,turn,x]) (by simpa only [z,step,turn,show w 0 = i from rfl] using first)
  intro m
  apply mul_right_cancel₀ pos.ne'
  rw [sub_mul,add_mul,mul_assoc,e,e,e,one_mul,step (m+1),a,f,o]
  have j : dot (U i) (X (w (m+1))) =
      2 * dot (U i) (U (w (m+1))) - dot (U i) (X (w m)) := by
    rw [step,a,subR,scaleR]
  simp only [subR,addR,scaleR,b]
  unfold B
  linear_combination -j

end
end Xu.Space
