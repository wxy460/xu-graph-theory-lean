import XuGraph.Chapter03.Straight

namespace Xu.Grid
open Set unitInterval UGraph
abbrev Point := ℤ × ℤ
def det (a b c : Point) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

abbrev same (a b c d : Point) :=
  (0 ≤ det a b c ∧ 0 ≤ det a b d ∧ 0 < det a b c + det a b d) ∨
  (det a b c ≤ 0 ∧ det a b d ≤ 0 ∧ det a b c + det a b d < 0)

variable {V E : Type*} (A : E → V × V) (P : V → Point)

def graph [Nonempty V] : UGraph V E := ⟨inferInstance,fun e => s((A e).1,(A e).2)⟩

abbrev test :=
  (∀ x y, P x = P y → x = y) ∧
  (∀ e, (A e).1 ≠ (A e).2) ∧
  (∀ e x, x ≠ (A e).1 → x ≠ (A e).2 → det (P (A e).1) (P (A e).2) (P x) ≠ 0) ∧
  (∀ e a, e ≠ a →
    same (P (A e).1) (P (A e).2) (P (A a).1) (P (A a).2) ∨
    same (P (A a).1) (P (A a).2) (P (A e).1) (P (A e).2))

noncomputable section
def point (a : Point) : ℂ := ⟨a.1,a.2⟩

theorem point_inj : Function.Injective point := by
  intro a b h
  simp only [point,Complex.mk.injEq,Int.cast_inj] at h
  exact Prod.ext h.1 h.2

def side (a b : Point) (z : ℂ) : ℝ :=
  ((b.1 : ℝ)-a.1)*(z.im-a.2) - ((b.2 : ℝ)-a.2)*(z.re-a.1)

theorem side_point (a b c : Point) : side a b (point c) = (det a b c : ℝ) := by
  simp [side,point,det]

theorem side_line (a b c d : Point) (u : I) :
    side a b (Path.segment (point c) (point d) u) =
      (1-(u : ℝ)) * det a b c + (u : ℝ) * det a b d := by
  rw [Path.segment_apply,AffineMap.lineMap_apply_module]
  have rr (r : ℝ) (z : ℂ) : (r • z).re = r * z.re := Complex.reCLM.map_smul r z
  have ii (r : ℝ) (z : ℂ) : (r • z).im = r * z.im := Complex.imCLM.map_smul r z
  simp only [side,point,det,Complex.add_re,Complex.add_im,Int.cast_sub,Int.cast_mul]
  erw [rr,rr,ii,ii]
  ring

theorem side_zero (a b : Point) (u : I) :
    side a b (Path.segment (point a) (point b) u) = 0 := by
  rw [side_line]
  simp [det,mul_comm]

theorem side_ne {a b c d : Point} (h : same a b c d) {u : I} (hu : u ∈ Ioo (0 : I) 1) :
    side a b (Path.segment (point c) (point d) u) ≠ 0 := by
  rw [side_line]
  have t : 0 < (u : ℝ) := hu.1
  have v : 0 < 1-(u : ℝ) := sub_pos.mpr hu.2
  rcases h with ⟨x,y,z⟩|⟨x,y,z⟩
  · apply ne_of_gt
    by_cases xp : 0 < det a b c
    · exact add_pos_of_pos_of_nonneg (mul_pos v (by exact_mod_cast xp))
        (mul_nonneg t.le (by exact_mod_cast y))
    exact add_pos_of_nonneg_of_pos (mul_nonneg v.le (by exact_mod_cast x))
      (mul_pos t (by exact_mod_cast (show 0 < det a b d by omega)))
  apply ne_of_lt
  by_cases xp : det a b c < 0
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg v (by exact_mod_cast xp))
      (mul_nonpos_of_nonneg_of_nonpos t.le (by exact_mod_cast y))
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos v.le (by exact_mod_cast x))
    (mul_neg_of_pos_of_neg t (by exact_mod_cast (show det a b d < 0 by omega)))

variable {A P}

def embedding (h : test A P) : V ↪ ℂ :=
  ⟨point ∘ P,fun x y r => h.1 x y (point_inj r)⟩

theorem avoids (h : test A P) (e : E) (t : I) (ht : t ∈ Ioo (0 : I) 1) (x : V) :
    Path.segment (embedding h (A e).1) (embedding h (A e).2) t ≠ embedding h x := by
  intro eq
  let p := Path.segment (embedding h (A e).1) (embedding h (A e).2)
  have i : Function.Injective p := segment_inj ((embedding h).injective.ne (h.2.1 e))
  have l : x ≠ (A e).1 := by rintro rfl;exact ht.1.ne' (i (eq.trans p.source.symm))
  have r : x ≠ (A e).2 := by rintro rfl;exact ht.2.ne (i (eq.trans p.target.symm))
  have u := side_zero (P (A e).1) (P (A e).2) t
  change Path.segment (point _) (point _) t = point (P x) at eq
  rw [eq,side_point] at u
  exact h.2.2.1 e x l r (by exact_mod_cast u)

theorem separated (h : test A P) (e f : E) (ne : e ≠ f) (t : I) (ht : t ∈ Ioo (0 : I) 1)
    (u : I) (hu : u ∈ Ioo (0 : I) 1) :
    Path.segment (embedding h (A e).1) (embedding h (A e).2) t ≠
      Path.segment (embedding h (A f).1) (embedding h (A f).2) u := by
  intro eq
  change Path.segment (point (P (A e).1)) (point (P (A e).2)) t =
    Path.segment (point (P (A f).1)) (point (P (A f).2)) u at eq
  rcases h.2.2.2 e f ne with a|a
  · apply side_ne a hu
    rw [← eq,side_zero]
  apply side_ne a ht
  rw [eq,side_zero]

variable [Nonempty V]

def drawing (h : test A P) : (graph A).PlaneGraph :=
  segmentMap (graph A) (embedding h) (fun e => (A e).1) (fun e => (A e).2)
    (fun _ => rfl) h.2.1 (avoids h) (separated h)

theorem straight (h : test A P) : (graph A).StraightPlanar :=
  ⟨drawing h,fun _ => rfl⟩

theorem simple (h : test A P) : (graph A).Simple := by
  refine ⟨fun e => ?_,fun e f r => ?_⟩
  · simpa only [Loop,graph,Sym2.mk_isDiag_iff] using h.2.1 e
  by_contra ne
  have b := h.2.2.2 e f ne
  change s((A e).1,(A e).2) = s((A f).1,(A f).2) at r
  rcases Sym2.eq_iff.mp r with ⟨x,y⟩|⟨x,y⟩ <;>
    simp [x,y,same,det,mul_comm] at b

end
end Xu.Grid
