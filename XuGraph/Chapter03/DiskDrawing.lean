import XuGraph.Chapter03.DiskArcs
import XuGraph.Chapter03.TreeFaces
import XuGraph.Chapter03.RadialAccess

namespace Xu.Disks
open Set Metric unitInterval
noncomputable section
variable {V E : Type*} {P : V ↪ ℂ} (D : Disks P) {K : Set ℂ} {x y : V}

def reaches (K : Set ℂ) (x y : V) := ∃ a ∈ closedBall (P x) (D.r x),
  ∃ b ∈ closedBall (P y) (D.r y), ArcJoin K a b

def avoidsOther (K : Set ℂ) (x y : V) := ∀ v, v ≠ x → v ≠ y →
  Disjoint K (closedBall (P v) (D.r v))

theorem draw_edge_access (ne : x ≠ y) (r : D.reaches K x y) (k : D.avoidsOther K x y) :
    ∃ p : Path (P x) (P y), Function.Injective p ∧ range p ⊆ D.corridor K ∧
    ∀ v, RadialAccess (range p) (P v) := by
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
  let M := p '' Icc s t
  let L := segment ℝ (P x) (p s)
  let N := segment ℝ (P y) (p t)
  let A := L ∪ M ∪ N
  have r1 : L ⊆ D.corridor K := D.wire_segment (sub ⟨s,left_mem_Icc.mpr g.le,rfl⟩) w
  have r2 : N ⊆ D.corridor K := D.wire_segment (sub ⟨t,right_mem_Icc.mpr g.le,rfl⟩) z
  have left : ArcJoin A (P x) (p s) := ArcJoin.line (subset_union_left.trans subset_union_left)
  have right : ArcJoin A (P y) (p t) := ArcJoin.line subset_union_right
  have mid : ArcJoin A (p s) (p t) := ArcJoin.subpath i g.le (subset_union_right.trans subset_union_left)
  obtain ⟨q,inj,b⟩ := ((left.trans mid).trans right.symm).take (P.injective.ne ne)
  refine ⟨q,inj,b.trans (union_subset (union_subset r1 (sub.trans subset_union_left)) r2),fun v => ?_⟩
  have m : RadialAccess M (P v) := RadialAccess.of_closed
    (isCompact_Icc.image p.continuous).isClosed
    (fun c => (sub c).2 v (mem_ball_self (D.pos v)))
  exact (((RadialAccess.line _ _ _).union m).union (RadialAccess.line _ _ _)).mono b

theorem draw_edge (ne : x ≠ y) (r : D.reaches K x y) (k : D.avoidsOther K x y) :
    ∃ p : Path (P x) (P y), Function.Injective p ∧ range p ⊆ D.corridor K := by
  obtain ⟨p,i,m,_⟩ := D.draw_edge_access ne r k
  exact ⟨p,i,m⟩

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

theorem realize_access {G : UGraph V E} (f l : E → V) (S : E → Set ℂ)
    (ends : ∀ e, s(f e,l e) = G.ends e)
    (ne : ∀ e, f e ≠ l e)
    (r : ∀ e, D.reaches (S e) (f e) (l e))
    (k : ∀ e, D.avoidsOther (S e) (f e) (l e))
    (sep : ∀ e i, ∀ a ∈ D.free, a ∈ S e ∩ S i → e = i) :
    ∃ R : G.PlaneGraph, R.point = P ∧ (∀ e, range (R.curve e) ⊆ D.corridor (S e)) ∧
      ∀ e v, RadialAccess (range (R.curve e)) (P v) := by
  choose p i m d using fun e => D.draw_edge_access (ne e) (r e) (k e)
  have a := fun e => D.interior_not_point (i e) (m e) (k e)
  have h (e : E) (t : I) (j : t ∈ Ioo (0 : I) 1) (b : E) (v : I)
      (eq : p e t = p b v) : e = b ∧ t = v := by
    obtain ⟨z,u,w⟩ := D.exclusive (m e (mem_range_self t))
      (m b (show p e t ∈ range (p b) from ⟨v,eq.symm⟩)) (a e t j)
    obtain rfl := sep e b z u w
    exact ⟨rfl,i e eq⟩
  exact ⟨⟨P,f,l,ends,p,a,h⟩,rfl,m,d⟩

theorem realize {G : UGraph V E} (f l : E → V) (S : E → Set ℂ)
    (ends : ∀ e, s(f e,l e) = G.ends e)
    (ne : ∀ e, f e ≠ l e)
    (r : ∀ e, D.reaches (S e) (f e) (l e))
    (k : ∀ e, D.avoidsOther (S e) (f e) (l e))
    (sep : ∀ e i, ∀ a ∈ D.free, a ∈ S e ∩ S i → e = i) :
    ∃ R : G.PlaneGraph, R.point = P ∧ ∀ e, range (R.curve e) ⊆ D.corridor (S e) := by
  obtain ⟨R,u,b,_⟩ := D.realize_access f l S ends ne r k sep
  exact ⟨R,u,b⟩

end
end Xu.Disks
