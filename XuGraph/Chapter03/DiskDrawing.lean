import XuGraph.Chapter03.DiskArcs
import XuGraph.Chapter03.TreeFaces

namespace Xu.Disks
open Set Metric unitInterval
noncomputable section
variable {V E : Type*} {P : V ↪ ℂ} (D : Disks P) {K : Set ℂ} {x y : V}

def reaches (K : Set ℂ) (x y : V) := ∃ a ∈ closedBall (P x) (D.r x),
  ∃ b ∈ closedBall (P y) (D.r y), ArcJoin K a b

def avoidsOther (K : Set ℂ) (x y : V) := ∀ v, v ≠ x → v ≠ y →
  Disjoint K (closedBall (P v) (D.r v))

theorem draw_edge (ne : x ≠ y) (r : D.reaches K x y) (k : D.avoidsOther K x y) :
    ∃ p : Path (P x) (P y), Function.Injective p ∧ range p ⊆ D.corridor K := by
  obtain ⟨a,u,b,v,j⟩ := r
  have sep := D.separate x y ne
  have ab : a ≠ b := fun e => disjoint_left.mp sep u (e.symm ▸ v)
  obtain ⟨p,i,m⟩ := j.take ab
  obtain ⟨s,t,g,w,z,h⟩ := cut_arc p u v sep
  have sub : p '' Icc s t ⊆ K ∩ D.free := by
    rintro _ ⟨d,l,rfl⟩
    have n := m (mem_range_self d)
    refine ⟨n,fun f => ?_⟩
    by_cases ax : f = x
    · subst f;exact (h d l).1
    by_cases ay : f = y
    · subst f;exact (h d l).2
    exact fun c => disjoint_left.mp (k f ax ay) n (ball_subset_closedBall c)
  have left := ArcJoin.line (D.wire_segment (sub ⟨s,left_mem_Icc.mpr g.le,rfl⟩) w)
  have right := ArcJoin.line (D.wire_segment (sub ⟨t,right_mem_Icc.mpr g.le,rfl⟩) z)
  have mid := (ArcJoin.subpath i g.le sub).mono
    (show K ∩ D.free ⊆ D.corridor K from subset_union_left)
  exact ((left.trans mid).trans right.symm).take (P.injective.ne ne)

theorem free_not_point {z : ℂ} (m : z ∈ D.free) (v : V) : z ≠ P v := by
  rintro rfl
  exact m v (mem_ball_self (D.pos v))

theorem interior_not_point {p : Path (P x) (P y)} (i : Function.Injective p)
    (m : range p ⊆ D.corridor K) (k : D.avoidsOther K x y)
    (t : I) (a : t ∈ Ioo (0 : I) 1) (v : V) : p t ≠ P v := by
  intro e
  have l : v ≠ x := by
    rintro rfl
    exact a.1.ne' (i (e.trans p.source.symm))
  have r : v ≠ y := by
    rintro rfl
    exact a.2.ne (i (e.trans p.target.symm))
  obtain ⟨b,c,n⟩ := D.center (m (show P v ∈ range p from ⟨t,e⟩))
  exact disjoint_left.mp (k v l r) c n

theorem realize {G : UGraph V E} (f l : E → V) (S : E → Set ℂ)
    (ends : ∀ e, s(f e,l e) = G.ends e)
    (ne : ∀ e, f e ≠ l e)
    (r : ∀ e, D.reaches (S e) (f e) (l e))
    (k : ∀ e, D.avoidsOther (S e) (f e) (l e))
    (sep : ∀ e i, ∀ a ∈ D.free, a ∈ S e ∩ S i → e = i) :
    ∃ R : G.PlaneGraph, R.point = P ∧ ∀ e, range (R.curve e) ⊆ D.corridor (S e) := by
  choose p i m using fun e => D.draw_edge (ne e) (r e) (k e)
  have a := fun e => D.interior_not_point (i e) (m e) (k e)
  have h (e : E) (t : I) (j : t ∈ Ioo (0 : I) 1) (b : E) (v : I)
      (eq : p e t = p b v) : e = b ∧ t = v := by
    obtain ⟨z,u,w⟩ := D.exclusive (m e (mem_range_self t))
      (m b (show p e t ∈ range (p b) from ⟨v,eq.symm⟩)) (a e t j)
    obtain rfl := sep e b z u w
    exact ⟨rfl,i e eq⟩
  exact ⟨⟨P,f,l,ends,p,a,h⟩,rfl,m⟩

end
end Xu.Disks
