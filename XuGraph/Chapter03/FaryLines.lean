import XuGraph.Chapter03.StraightReduction

namespace Xu.Fary
open Set unitInterval
noncomputable section
variable {a b c d u v z : ℂ} {s t x y m : ℝ}

def Inside (a b z : ℂ) := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (1-t) • a + t • b
def level (m : ℝ) (a : ℂ) := a.im + m * a.re
def Bounds (a b v : ℂ) (m : ℝ) := level m a ≤ level m v ∧ level m b ≤ level m v
def Sees (a b v : ℂ) := ∃ m, Bounds a b v m

theorem Inside.of_segment {t : I} (u : t ∈ Ioo (0 : I) 1) :
    Inside a b (Path.segment a b t) :=
  ⟨t,u.1,u.2,by rw [Path.segment_apply,AffineMap.lineMap_apply_module];rfl⟩

theorem Inside.symm (h : Inside a b z) : Inside b a z := by
  obtain ⟨t,i,j,rfl⟩ := h
  exact ⟨1-t,by linarith,by linarith,by rw [sub_sub_cancel,add_comm]⟩

theorem line_value (a b : ℂ) (t m : ℝ) :
    level m ((1-t) • a + t • b) = (1-t)*level m a + t*level m b := by
  have rr (r : ℝ) (z : ℂ) : (r • z).re = r * z.re := Complex.reCLM.map_smul r z
  have ii (r : ℝ) (z : ℂ) : (r • z).im = r * z.im := Complex.imCLM.map_smul r z
  simp only [level,Complex.add_re,Complex.add_im,rr,ii]
  ring

theorem Inside.le (h : Inside a b z) (i : level m a ≤ x) (j : level m b ≤ x) :
    level m z ≤ x := by
  obtain ⟨t,u,v,rfl⟩ := h
  rw [line_value]
  linarith [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr v.le),mul_le_mul_of_nonneg_left j u.le]

theorem Inside.rises (h : Inside a b z) (i : level m a < level m b) :
    level m a < level m z := by
  obtain ⟨t,u,_,rfl⟩ := h
  rw [line_value]
  linarith [mul_pos u (sub_pos.mpr i)]

theorem Inside.new_edges (h : Inside a c z) (g : Inside b c z)
    (i : level m a = level m b) (j : level m a < level m c) : a = b := by
  obtain ⟨s,_,k,rfl⟩ := h
  obtain ⟨t,_,_,r⟩ := g
  have l := congrArg (level m) r
  rw [line_value,line_value,← i] at l
  have e : s * (level m c - level m a) = t * (level m c - level m a) := by linarith
  have q := mul_right_cancel₀ (sub_ne_zero.mpr j.ne') e
  subst t
  exact smul_right_injective ℂ (sub_ne_zero.mpr k.ne') (add_right_cancel r)

theorem level_eq (n : a.re ≠ b.re) : ∃ m, level m a = level m b := by
  refine ⟨(b.im-a.im)/(a.re-b.re),?_⟩
  unfold level
  have h := div_mul_cancel₀ (b.im-a.im) (sub_ne_zero.mpr n)
  linarith

theorem Sees.at_end (h : a = v ∨ a.re ≠ v.re) : Sees a v v := by
  rcases h with rfl|h
  · exact ⟨0,le_rfl,le_rfl⟩
  obtain ⟨m,i⟩ := level_eq h
  exact ⟨m,i.le,le_rfl⟩

theorem Sees.left (i : a.re ≤ v.re) (j : b.re ≤ v.re)
    (p : a.re = v.re → a = v) (q : b.re = v.re → b = v) : Sees a b v := by
  have l (a : ℂ) (h : a.re ≤ v.re) (t : a.re = v.re → a = v) :
      ∃ m : ℝ, ∀ n ≥ m, level n a ≤ level n v := by
    rcases h.eq_or_lt with k|k
    · rw [t k];exact ⟨0,fun _ _ => le_rfl⟩
    obtain ⟨r,g⟩ := level_eq k.ne
    refine ⟨r,fun n w => ?_⟩
    unfold level at *
    linarith [mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr h)]
  obtain ⟨m,f⟩ := l a i p
  obtain ⟨n,g⟩ := l b j q
  exact ⟨max m n,f _ (le_max_left _ _),g _ (le_max_right _ _)⟩

theorem Sees.right (i : v.re ≤ a.re) (j : v.re ≤ b.re)
    (p : a.re = v.re → a = v) (q : b.re = v.re → b = v) : Sees a b v := by
  have l (a : ℂ) (h : v.re ≤ a.re) (t : a.re = v.re → a = v) :
      ∃ m : ℝ, ∀ n ≤ m, level n a ≤ level n v := by
    rcases h.eq_or_lt with k|k
    · rw [t k.symm];exact ⟨0,fun _ _ => le_rfl⟩
    obtain ⟨r,g⟩ := level_eq k.ne
    refine ⟨r,fun n w => ?_⟩
    unfold level at *
    linarith [mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr h)]
  obtain ⟨m,f⟩ := l a i p
  obtain ⟨n,g⟩ := l b j q
  exact ⟨min m n,f _ (min_le_left _ _),g _ (min_le_right _ _)⟩

end
end Xu.Fary
