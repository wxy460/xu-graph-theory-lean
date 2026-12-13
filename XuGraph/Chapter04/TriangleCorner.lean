import XuGraph.Chapter04.TriangleChart

namespace Xu.Dissection.Tris
open Set
noncomputable section
variable {E : Type*} {t : E → Tri} {s : ℝ}

structure Start (t : E → Tri) (s : ℝ) : Prop extends Grid t where
  tile : ∃ i, t i = ⟨true,0,0,s⟩
  beyond : ∃ a > s, ∀ x, s < x → x < a → present t x 0 ∧ clear t x 0

def Pinned (t : E → Tri) := ∀ i y z, 0 < y → y < z → t i ≠ ⟨false,0,y,z⟩

theorem Start.pos (h : Start t s) : 0 < s := by
  obtain ⟨i,m⟩ := h.tile
  simpa [m] using h.positive i

theorem Start.rim (h : Start t s) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : x+y ≤ s)
    (d : y = 0 ∨ x+y = s) : present t x y ∧ clear t x y := by
  obtain ⟨i,m⟩ := h.tile
  have e : (t i).hit x y := by simp [m,Tri.hit,a,b,c]
  refine ⟨⟨i,e⟩,h.toGrid.boundary e ?_⟩
  simp only [m,Tri.inner,↓reduceIte]
  rintro ⟨_,q,r⟩
  rcases d with h|h <;> linarith

theorem Start.near [Finite E] (h : Start t s) :
    ∃ i z, 0 < z ∧ (t i).hit s 0 ∧ (t i).hit (s-z) (2*z) := by
  obtain ⟨a,p,k⟩ := h.beyond
  let f (z : ℝ) := s-z
  let g (z : ℝ) := 2*z
  have hs := h.pos
  have l : 0 < min (s/4) ((a-s)/2) := lt_min (by linarith) (by linarith)
  have r (z : ℝ) (hz : 0 < z) (m : z < min (s/4) ((a-s)/2)) : present t (f z) (g z) := by
    obtain ⟨u,v⟩ := lt_min_iff.mp m
    have j := (h.rim (x := s-4*z) (y := 4*z) (by linarith) (by linarith)
      (by linarith) (.inr (by ring))).1
    have q := (k (s+2*z) (by linarith) (by linarith)).1
    convert h.mid _ _ _ _ j q using 1 <;> dsimp [f,g] <;> ring
  obtain ⟨i,b,z,c,d,_⟩ := on_ray (S := fun i => {z | (t i).hit (f z) (g z)})
    (fun i => (t i).closed_hit (by unfold f; fun_prop) (by unfold g; fun_prop)) l r
  refine ⟨i,z,d,?_,c⟩
  change (t i).hit (f 0) (g 0) at b
  simpa [f,g] using b

theorem Start.neighbor [Finite E] (h : Start t s) :
    ∃ q > 0, q ≠ s ∧ ∃ i, t i = ⟨false,s,q,q⟩ := by
  obtain ⟨i,z,hz,u,v⟩ := h.near
  obtain ⟨a,p,k⟩ := h.beyond
  have hs := h.pos
  generalize ht : t i = T at u v
  obtain ⟨b,x,y,w⟩ := T
  cases b
  · simp only [Tri.hit,Bool.false_eq_true,↓reduceIte] at u v
    obtain ⟨c,_,f⟩ := u
    obtain ⟨_,d,_⟩ := v
    have g : x = s := by
      by_contra u
      obtain ⟨r,l,m⟩ := exists_between (lt_min p (lt_of_le_of_ne c (Ne.symm u)))
      obtain ⟨o,t'⟩ := lt_min_iff.mp m
      apply (k r l o).2 i
      simp only [ht,Tri.inner,Bool.false_eq_true,↓reduceIte]
      exact ⟨t',by linarith,by linarith⟩
    subst x
    have l : y = w := by
      by_contra u
      obtain ⟨r,m,n⟩ := exists_between (max_lt hs (show s+y-w < s by have := lt_of_le_of_ne (show y ≤ w by linarith) u; linarith))
      obtain ⟨l,o⟩ := max_lt_iff.mp m
      apply (h.rim l.le le_rfl (by linarith) (.inl rfl)).2 i
      simp only [ht,Tri.inner,Bool.false_eq_true,↓reduceIte]
      exact ⟨n,by linarith,by linarith⟩
    subst w
    refine ⟨y,by linarith,?_,i,ht⟩
    obtain ⟨j,r⟩ := h.tile
    intro e
    have ij : i = j := h.unique (by simpa [ht,r] using e)
    subst j
    rw [ht] at r
    simp at r
  · simp only [Tri.hit,↓reduceIte] at u v
    obtain ⟨_,d,_⟩ := u
    obtain ⟨c,_,f⟩ := v
    obtain ⟨r,m,n⟩ := exists_between (max_lt hs (show x < s by linarith))
    obtain ⟨l,o⟩ := max_lt_iff.mp m
    exfalso
    apply (h.rim l.le (sub_nonneg.mpr n.le) (by linarith) (.inr (by linarith))).2 i
    simp only [ht,Tri.inner,↓reduceIte]
    exact ⟨o,by linarith,by linarith⟩

end
end Xu.Dissection.Tris
