import XuGraph.Chapter03.OuterFaceExamples

namespace Xu.UGraph.Representation
open Set Metric
variable {V E : Type*} {G : UGraph V E} [Finite V] [Finite E] (R : G.PlaneGraph)

theorem exterior_ray (x w : ℂ) (n : w ≠ 0) (h : ∀ t : ℝ, 0 < t → x + t • w ∉ R.carrier) :
    x ∈ closure R.exterior.points := by
  let f (t : ℝ) := x + t • w
  let S := f '' Ioi 0
  have a : Continuous f := by
    simp only [f,Complex.real_smul]
    fun_prop
  have b : IsPreconnected S := isPreconnected_Ioi.image _ a.continuousOn
  have s : S ⊆ R.carrierᶜ := by rintro _ ⟨t,p,rfl⟩;exact h t p
  have i : f 1 ∈ S := ⟨1,mem_Ioi.mpr zero_lt_one,rfl⟩
  let U := Region.atPoint (s i)
  have j := U.maximal b s i (Region.contains (s i))
  have e : U = R.exterior := by
    apply R.exterior_unique.unique _ R.exterior_spec
    intro d
    obtain ⟨r,u⟩ := d.subset_ball 0
    let t := max 1 ((r + ‖x‖) / ‖w‖)
    have o : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have k := mem_ball.mp (u (j (show f t ∈ S from ⟨t,o,rfl⟩)))
    rw [dist_zero_right] at k
    have y := norm_sub_le (f t) x
    rw [show f t - x = t • w by simp [f],Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos o] at y
    have z := (div_le_iff₀ (norm_pos_iff.mpr n)).mp (show (r + ‖x‖) / ‖w‖ ≤ t from le_max_right _ _)
    linarith
  rw [← e]
  apply closure_mono j
  apply a.continuousOn.image_closure
  exact ⟨0,by rw [closure_Ioi];exact self_mem_Ici,by simp [f]⟩

end Xu.UGraph.Representation

namespace Xu.Grid
open Set unitInterval
variable {V E : Type*} {A : E → V × V} {P : V → Point} [Nonempty V]

def turn (b : Bool) : ℤ := if b then 1 else -1

abbrev Hull (A : E → V × V) (P : V → Point) (e : E) :=
  ∃ b : Bool, (∀ v, 0 ≤ turn b * det (P (A e).1) (P (A e).2) (P v)) ∧
    ∃ v, 0 < turn b * det (P (A e).1) (P (A e).2) (P v)

theorem ray_side (a b : Point) (x z : ℂ) (t : ℝ) :
    side a b (x + t • (x-z)) = (1+t) * side a b x - t * side a b z := by
  have rr : (t • (x-z)).re = t * (x-z).re := Complex.reCLM.map_smul t _
  have ii : (t • (x-z)).im = t * (x-z).im := Complex.imCLM.map_smul t _
  simp only [side,Complex.add_re,Complex.add_im,rr,ii,
    Complex.sub_re,Complex.sub_im]
  ring

theorem hull_edge [Finite V] [Finite E] (h : test A P) {e : E} (k : Hull A P e) :
    e ∈ (drawing h).boundary (drawing h).exterior := by
  obtain ⟨b,g,v,l⟩ := k
  let a := P (A e).1
  let c := P (A e).2
  let w : ℝ := turn b
  have i (z : ℂ) (m : z ∈ (drawing h).carrier) : 0 ≤ w * side a c z := by
    rcases m with ⟨u,rfl⟩|m
    · change 0 ≤ (turn b : ℝ) * side a c (point (P u))
      rw [side_point]
      exact_mod_cast g u
    obtain ⟨d,t,rfl⟩ := mem_iUnion.mp m
    change 0 ≤ w * side a c (Path.segment (point (P (A d).1)) (point (P (A d).2)) t)
    rw [side_line,mul_add,mul_left_comm w,mul_left_comm w (t : ℝ)]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (by dsimp [w,a,c];exact_mod_cast g (A d).1))
      (mul_nonneg t.2.1 (by dsimp [w,a,c];exact_mod_cast g (A d).2))
  obtain ⟨t,j⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  let x := (drawing h).curve e t
  let z := point (P v)
  have m : 0 < w * side a c z := by
    rw [show z = point (P v) from rfl,side_point]
    dsimp [w,a,c]
    exact_mod_cast l
  have r : side a c x = 0 := side_zero a c t
  have n : x - z ≠ 0 := sub_ne_zero.mpr (by intro q;rw [← q,r,mul_zero] at m;exact lt_irrefl _ m)
  refine ⟨t,j,(drawing h).exterior_ray x (x-z) n ?_,
    fun d => (drawing h).exterior.outside (interior_subset d) ((drawing h).edge_mem e t)⟩
  intro u p q
  have o := i _ q
  rw [ray_side,r,mul_zero,zero_sub,mul_neg,mul_left_comm] at o
  exact (neg_neg_of_pos (mul_pos p m)).not_ge o

theorem hull_outer [Finite V] [Finite E] (h : test A P)
    (k : ∀ v, ∃ e, (v = (A e).1 ∨ v = (A e).2) ∧ Hull A P e) : (graph A).Outerplanar := by
  refine ⟨drawing h,(drawing h).exterior,(drawing h).exterior_spec,fun v => ?_⟩
  obtain ⟨e,m,l⟩ := k v
  exact (drawing h).touches_of_inc (hull_edge h l) (Sym2.mem_iff.mpr m)

end Xu.Grid
