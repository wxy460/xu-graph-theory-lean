import XuGraph.Chapter03.SimpleArcs
import Mathlib.Analysis.Normed.Affine.AddTorsor

namespace Xu
open Set Metric unitInterval Topology
noncomputable section

theorem cut_arc {x y a b : ℂ} {r s : ℝ} (p : Path a b) (u : a ∈ closedBall x r)
    (v : b ∈ closedBall y s) (h : Disjoint (closedBall x r) (closedBall y s)) :
    ∃ i j : I, i < j ∧ p i ∈ sphere x r ∧ p j ∈ sphere y s ∧
      ∀ t ∈ Icc i j, p t ∉ ball x r ∧ p t ∉ ball y s := by
  let A := p ⁻¹' closedBall x r
  let B := p ⁻¹' closedBall y s
  have ca : IsClosed A := isClosed_closedBall.preimage p.continuous
  have cb : IsClosed B := isClosed_closedBall.preimage p.continuous
  have a0 : (0 : I) ∈ A := by change p 0 ∈ closedBall x r;rwa [p.source]
  have b1 : (1 : I) ∈ B := by change p 1 ∈ closedBall y s;rwa [p.target]
  obtain ⟨j,hj,lo⟩ := cb.isCompact.exists_isLeast ⟨1,b1⟩
  obtain ⟨i,⟨hi,le⟩,up⟩ := (ca.inter (isClosed_Iic (a := j))).isCompact.exists_isGreatest
    ⟨0,a0,show (0 : I) ≤ j from bot_le⟩
  have n : i ≠ j := by rintro rfl;exact disjoint_left.mp h hi hj
  have xj : r < dist (p j) x := lt_of_not_ge fun m => disjoint_left.mp h (mem_closedBall.mpr m) hj
  have yi : s < dist (p i) y := lt_of_not_ge fun m => disjoint_left.mp h hi (mem_closedBall.mpr m)
  have eqi : p i ∈ sphere x r := by
    obtain ⟨t,⟨l,m⟩,e⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) (p.continuous.dist continuous_const).continuousOn
      (show r ∈ Icc (dist (p i) x) (dist (p j) x) from ⟨mem_closedBall.mp hi,xj.le⟩)
    have eq : i = t := le_antisymm l (up (show t ∈ A ∩ Iic j from ⟨mem_closedBall.mpr e.le,m⟩))
    exact mem_sphere.mpr (eq.symm ▸ e)
  have eqj : p j ∈ sphere y s := by
    obtain ⟨t,⟨_,m⟩,e⟩ := isPreconnected_Icc.intermediate_value
      (right_mem_Icc.mpr le) (left_mem_Icc.mpr le) (p.continuous.dist continuous_const).continuousOn
      (show s ∈ Icc (dist (p j) y) (dist (p i) y) from ⟨mem_closedBall.mp hj,yi.le⟩)
    have eq : t = j := le_antisymm m (lo (show t ∈ B from mem_closedBall.mpr e.le))
    exact mem_sphere.mpr (eq ▸ e)
  refine ⟨i,j,lt_of_le_of_ne le n,eqi,eqj,fun t m => ⟨fun k => ?_,fun k => ?_⟩⟩
  · have eq := le_antisymm m.1 (up (show t ∈ A ∩ Iic j from ⟨ball_subset_closedBall k,m.2⟩))
    subst t
    exact (mem_ball.mp k).ne (mem_sphere.mp eqi)
  have eq := le_antisymm m.2 (lo (show t ∈ B from ball_subset_closedBall k))
  subst t
  exact (mem_ball.mp k).ne (mem_sphere.mp eqj)

theorem radial_segment {o z a : ℂ} {r : ℝ} (p : 0 < r) (h : a ∈ sphere o r)
    (m : z ∈ segment ℝ o a) :
    z = a ∨ z ∈ ball o r := by
  have m := (segment_eq_image_lineMap ℝ o a).subset m
  obtain ⟨t,⟨l,u⟩,rfl⟩ := m
  rcases u.eq_or_lt with rfl|k
  · exact .inl (by simp)
  right
  rw [mem_ball,dist_lineMap_left,Real.norm_of_nonneg l,dist_comm o,mem_sphere.mp h]
  exact (mul_lt_mul_of_pos_right k p).trans_eq (one_mul r)

theorem radial_unique {o z a b : ℂ} {r : ℝ} (p : 0 < r) (n : z ≠ o)
    (h : a ∈ sphere o r) (k : b ∈ sphere o r)
    (m : z ∈ segment ℝ o a) (t : z ∈ segment ℝ o b) : a = b := by
  have m := (segment_eq_image_lineMap ℝ o a).subset m
  have t := (segment_eq_image_lineMap ℝ o b).subset t
  obtain ⟨u,⟨l,_⟩,rfl⟩ := m
  obtain ⟨v,⟨q,_⟩,e⟩ := t
  have d := congrArg (fun a => dist a o) e
  simp only [dist_lineMap_left,Real.norm_of_nonneg q,Real.norm_of_nonneg l,
    dist_comm o a,dist_comm o b,mem_sphere.mp h,mem_sphere.mp k] at d
  have eq := mul_right_cancel₀ p.ne' d
  subst v
  have u0 : u ≠ 0 := by rintro rfl;exact n (by simp)
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,add_right_inj] at e
  exact (smul_right_injective ℂ u0 e).symm

structure Disks {V : Type*} (P : V ↪ ℂ) where
  r : V → ℝ
  pos : ∀ v, 0 < r v
  separate : ∀ v w, v ≠ w → Disjoint (closedBall (P v) (r v)) (closedBall (P w) (r w))

namespace Disks
variable {V : Type*} {P : V ↪ ℂ} (D : Disks P)

def free : Set ℂ := {z | ∀ v, z ∉ ball (P v) (D.r v)}

def corridor (K : Set ℂ) : Set ℂ := (K ∩ D.free) ∪
  {z | ∃ v a, a ∈ K ∩ D.free ∧ a ∈ sphere (P v) (D.r v) ∧
    z ∈ segment ℝ (P v) a ∧ z ∈ ball (P v) (D.r v)}

theorem wire_segment {K : Set ℂ} {v : V} {a : ℂ} (m : a ∈ K ∩ D.free)
    (h : a ∈ sphere (P v) (D.r v)) : segment ℝ (P v) a ⊆ D.corridor K := by
  intro z l
  rcases radial_segment (D.pos v) h l with rfl|b
  · exact .inl m
  exact .inr ⟨v,a,m,h,l,b⟩

theorem exclusive {K L : Set ℂ} {z : ℂ} (hk : z ∈ D.corridor K)
    (hl : z ∈ D.corridor L) (n : ∀ v, z ≠ P v) :
    ∃ a ∈ D.free, a ∈ K ∩ L := by
  rcases hk with ⟨m,r⟩|⟨v,a,ha,p,s,t⟩ <;> rcases hl with ⟨l,q⟩|⟨w,b,hb,h,u,d⟩
  · exact ⟨z,r,m,l⟩
  · exact (r w d).elim
  · exact (q v t).elim
  have eq : v = w := by
    by_contra ne
    exact disjoint_left.mp (D.separate v w ne) (ball_subset_closedBall t) (ball_subset_closedBall d)
  subst w
  have e := radial_unique (D.pos v) (n v) p h s u
  subst b
  exact ⟨a,ha.2,ha.1,hb.1⟩

theorem center {K : Set ℂ} {v : V} (h : P v ∈ D.corridor K) :
    ∃ a ∈ K, a ∈ closedBall (P v) (D.r v) := by
  rcases h with ⟨_,f⟩|⟨w,a,m,b,_,n⟩
  · exact (f v (mem_ball_self (D.pos v))).elim
  have eq : v = w := by
    by_contra ne
    exact disjoint_left.mp (D.separate v w ne) (mem_closedBall_self (D.pos v).le)
      (ball_subset_closedBall n)
  subst w
  exact ⟨a,m.1,mem_closedBall.mpr (mem_sphere.mp b).le⟩

end Disks
end
end Xu
