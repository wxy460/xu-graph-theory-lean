import XuGraph.Chapter03.SpaceDrawing

namespace Xu.Space
open Set unitInterval UGraph
noncomputable section

def moment (a : ℝ) : Space := (a,a^2,a^3)
def variance (z : Space) : ℝ := z.2.1 - z.1^2

theorem variance_pos {a b : ℝ} (d : a ≠ b) {t : I} (u : t ∈ Ioo (0 : I) 1) :
    0 < variance (Path.segment (moment a) (moment b) t) := by
  have e : variance (Path.segment (moment a) (moment b) t) = height t * (a-b)^2 := by
    rw [Path.segment_apply,AffineMap.lineMap_apply_module]
    simp [variance,moment,height]
    ring
  rw [e]
  exact mul_pos (high u) (sq_pos_of_ne_zero (sub_ne_zero.mpr d))

theorem moments {a b : ℝ} {z : Space} {t : I} (h : Path.segment (moment a) (moment b) t = z) :
    z.2.1 = (a+b)*z.1-a*b ∧ z.2.2 = (a+b)*z.2.1-a*b*z.1 := by
  subst z
  rw [Path.segment_apply,AffineMap.lineMap_apply_module]
  simp [moment]
  constructor <;> ring

theorem pair_unique {a b c d : ℝ} (ab : a ≠ b) {t u : I} (k : t ∈ Ioo (0 : I) 1)
    (r : Path.segment (moment a) (moment b) t = Path.segment (moment c) (moment d) u) :
    s(a,b) = s(c,d) := by
  let z := Path.segment (moment a) (moment b) t
  have v : 0 < z.2.1 - z.1^2 := variance_pos ab k
  obtain ⟨p,q⟩ := moments (a := a) (b := b) (t := t) (z := z) rfl
  obtain ⟨i,j⟩ := moments (a := c) (b := d) (t := u) (z := z) r.symm
  have w : (a+b-(c+d)) * (z.2.1 - z.1^2) = 0 := by
    linear_combination j - q + z.1 * (p-i)
  have sum := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_right v.ne')
  have prod : a*b = c*d := by rw [sum] at p;linarith
  have l : (a-c)*(a-d) = 0 := by linear_combination a * sum - prod
  rcases mul_eq_zero.mp l with l|l
  · exact Sym2.eq_iff.mpr (.inl ⟨sub_eq_zero.mp l,by linarith⟩)
  exact Sym2.eq_iff.mpr (.inr ⟨sub_eq_zero.mp l,by linarith⟩)

variable {V E : Type*} [Fintype V] {G : UGraph V E}

def sites : V ↪ Space :=
  ⟨fun x => moment (index x),fun _ _ h => index.injective (congrArg Prod.fst h)⟩

theorem straight (s : G.Simple) : ∃ R : G.Representation Space, R.Straight := by
  let f (e : E) := (G.ends e).out.1
  let l (e : E) := (G.ends e).out.2
  have ends (e : E) : s(f e,l e) = G.ends e := (G.ends e).out_eq
  have ne (e) : f e ≠ l e := by
    have b := s.1 e
    rwa [Loop,← ends,Sym2.mk_isDiag_iff] at b
  have av (e t) (u : t ∈ Ioo (0 : I) 1) (v : V) :
      Path.segment (sites (f e)) (sites (l e)) t ≠ sites v := by
    intro eq
    have p : 0 < variance (Path.segment (sites (f e)) (sites (l e)) t) :=
      variance_pos (index.injective.ne (ne e)) u
    rw [eq] at p
    simp [sites,moment,variance] at p
  have sep (e a : E) (n : e ≠ a) (t : I) (u : t ∈ Ioo (0 : I) 1)
      (r : I) (_h : r ∈ Ioo (0 : I) 1) :
      Path.segment (sites (f e)) (sites (l e)) t ≠ Path.segment (sites (f a)) (sites (l a)) r := by
    intro eq
    have k := pair_unique (index.injective.ne (ne e)) (c := index (f a)) (d := index (l a)) u
      (u := r) eq
    apply n
    apply s.2
    rw [← ends e,← ends a]
    exact Sym2.map.injective index.injective k
  exact ⟨segmentMap G sites f l ends ne av sep,fun _ => rfl⟩

end
end Xu.Space
