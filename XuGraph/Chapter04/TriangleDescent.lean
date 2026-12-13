import XuGraph.Chapter04.TriangleCorner
import Mathlib.Data.Finset.Max

namespace Xu.Dissection.Tris
noncomputable section
variable {E : Type*} {t : E → Tri} {s q : ℝ} {i : E}

theorem Start.smaller (h : Start t s) (hq : q < s) (hq' : 0 < q)
    (m : t i = ⟨false,s,q,q⟩) : Start (flip t s) q ∧ Pinned (flip t s) := by
  constructor
  · refine ⟨h.flip_grid s,⟨i,?_⟩,s,hq,fun x l r => ?_⟩
    · simp [flip,m,Tri.flip]
    rw [flip_present,flip_clear,add_zero]
    exact h.rim (sub_nonneg.mpr r.le) (hq'.trans l).le (by linarith) (.inr (by ring))
  intro j y z l r b
  obtain ⟨a,u,k⟩ := h.beyond
  obtain ⟨d,d0,d1⟩ := exists_between (lt_min (sub_pos.mpr u) l)
  obtain ⟨d2,d3⟩ := lt_min_iff.mp d1
  have e : clear (flip t s) (-d) d := by
    rw [flip_clear,neg_add_cancel]
    exact (k _ (by linarith) (by linarith)).2
  apply e j
  simp only [b,Tri.inner,Bool.false_eq_true,↓reduceIte]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Start.larger (h : Start t s) (hq : s < q)
    (m : t i = ⟨false,s,q,q⟩) : Start (turn t s) s := by
  obtain ⟨j,v⟩ := h.tile
  refine ⟨h.turn_grid s,⟨j,by simp [turn,v,Tri.turn]⟩,q,hq,fun x l r => ?_⟩
  rw [turn_present,turn_clear,sub_zero]
  have p : (t i).hit (s-x) x := by
    simp only [m,Tri.hit,Bool.false_eq_true,↓reduceIte]
    exact ⟨by linarith [h.pos],r.le,by linarith⟩
  refine ⟨⟨i,p⟩,h.toGrid.boundary p ?_⟩
  simp only [m,Tri.inner,Bool.false_eq_true,↓reduceIte]
  rintro ⟨_,_,w⟩
  linarith

theorem turn_old (m : turn t s i = ⟨false,s,q,q⟩) : t i = ⟨false,0,s,q⟩ := by
  unfold turn at m
  generalize t i = u at *
  obtain ⟨b,x,y,z⟩ := u
  simp only [Tri.turn,Tri.mk.injEq] at m
  obtain ⟨rfl,rfl,k,rfl⟩ := m
  simp at k
  simp [show x = 0 by linarith]

variable [Finite E]

theorem Start.descent (h : Start t s) (p : Pinned t) :
    ∃ r < s, ∃ u : E → Tri, Start u r ∧ Pinned u ∧ ∀ j, (u j).size = (t j).size := by
  obtain ⟨q,l,n,i,m⟩ := h.neighbor
  rcases n.lt_or_gt with e|e
  · have b := h.smaller e l m
    exact ⟨q,e,_,b.1,b.2,fun _ => rfl⟩
  have k := h.larger e m
  obtain ⟨r,o,w,j,a⟩ := k.neighbor
  have y : r < s := lt_of_not_ge fun z => p j s r h.pos
    (lt_of_le_of_ne z w.symm) (turn_old a)
  have d := k.smaller y o a
  exact ⟨r,y,_,d.1,d.2,fun _ => rfl⟩

theorem Start.impossible (h : Start t s) (p : Pinned t) : False := by
  classical
  letI := Fintype.ofFinite E
  let S := Finset.univ.filter fun i : E => ∃ u : E → Tri, Start u (t i).size ∧
    Pinned u ∧ ∀ j, (u j).size = (t j).size
  have b : S.Nonempty := by
    obtain ⟨i,m⟩ := h.tile
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,by simpa [m] using h,p,fun _ => rfl⟩⟩
  obtain ⟨i,a,k⟩ := Finset.exists_min_image S (fun i => (t i).size) b
  obtain ⟨u,l,x,v⟩ := (Finset.mem_filter.mp a).2
  obtain ⟨r,o,w,c,d,z⟩ := l.descent x
  obtain ⟨j,m⟩ := c.tile
  have ej : (t j).size = r := by rw [← v,← z,m]
  have n : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,ej.symm ▸ c,d,
    fun j => (z j).trans (v j)⟩
  exact o.not_ge ((k j n).trans_eq ej)

theorem no_grid {w : ℝ} (h : Grid t)
    (all : ∀ x y, present t x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ w)
    (sm : ∀ i, (t i).size < w) (hw : 0 < w) : False := by
  obtain ⟨i,m⟩ := (all 0 0).mpr ⟨le_rfl,le_rfl,by linarith⟩
  have l : ∀ x y, (t i).hit x y → 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ w :=
    fun x y b => (all x y).mp ⟨i,b⟩
  have op := h.positive i
  have ow := sm i
  generalize eq : t i = u at l m op ow
  obtain ⟨b,x,y,s⟩ := u
  change 0 < s at op
  change s < w at ow
  cases b
  · simp only [Tri.hit,Bool.false_eq_true,↓reduceIte] at m l
    obtain ⟨a,d,g⟩ := m
    have f := (l (x-s) y ⟨by linarith,le_rfl,by linarith⟩).1
    have e := (l x (y-s) ⟨le_rfl,by linarith,by linarith⟩).2.1
    linarith
  simp only [Tri.hit,↓reduceIte] at m l
  obtain ⟨a,d,g⟩ := m
  obtain ⟨f,e,_⟩ := l x y ⟨le_rfl,le_rfl,by linarith⟩
  have b : Start t s := by
    refine ⟨h,⟨i,by rw [eq,le_antisymm a f,le_antisymm d e]⟩,w,ow,fun z u v => ?_⟩
    refine ⟨(all _ _).mpr ⟨(op.trans u).le,le_rfl,by linarith⟩,?_⟩
    intro j n
    have k : ∃ y < 0, (t j).hit z y := by
      unfold Tri.hit
      unfold Tri.inner at n
      split at n <;> rename_i hb <;> obtain ⟨g₁,g₂,g₃⟩ := n
      · simp only [if_pos hb]
        exact ⟨_,g₂,g₁.le,le_rfl,by linarith⟩
      simp only [if_neg hb]
      exact ⟨(t j).a+(t j).b-(t j).size-z,by linarith,g₁.le,by linarith,by linarith⟩
    obtain ⟨y,r,k⟩ := k
    exact r.not_ge ((all z y).mp ⟨j,k⟩).2.1
  apply b.impossible
  intro j a d c k e
  have r : (t j).hit 0 (a-d) := by
    simp only [e,Tri.hit,Bool.false_eq_true,↓reduceIte]
    exact ⟨le_rfl,by linarith,by linarith⟩
  exact (sub_neg.mpr k).not_ge ((all 0 _).mp ⟨j,r⟩).2.1

end
end Xu.Dissection.Tris
