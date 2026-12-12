import XuGraph.Chapter03.PlaneLog

namespace Xu.PlaneLog
open Set Metric Topology Filter Bornology
open Complex (exp log)
noncomputable section
variable {K : Set ℂ} {x y : ℂ}

theorem near_puncture (k : IsClosed K) (n : x ∉ K) :
    ∀ᶠ y in 𝓝 x, HasLog K (fun z => puncture y z / puncture x z) := by
  obtain ⟨r,b,h⟩ := Metric.isOpen_iff.mp k.isOpen_compl x n
  filter_upwards [ball_mem_nhds x b] with y e
  have nz := fun z m => puncture_ne (z := z) m n
  apply near_one ((puncture_continuous y).continuousOn.div
    (puncture_continuous x).continuousOn nz)
  intro z m
  have q : r ≤ dist z x := le_of_not_gt fun a => h (mem_ball.mpr a) m
  have l : ‖x - y‖ < ‖puncture x z‖ := by simpa [dist_eq_norm,puncture] using
    (show dist x y < dist z x from (dist_comm x y).trans_lt ((mem_ball.mp e).trans_le q))
  rw [Pi.div_apply,div_sub_one (nz z m),show puncture y z - puncture x z = x - y by
    simp only [puncture];abel, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (nz z m))).mpr l

theorem same_region (k : IsClosed K) (U : Region K) (a : x ∈ U.points) (b : y ∈ U.points) :
    HasLog K (fun z => puncture x z / puncture y z) := by
  apply U.connected.isPreconnected.induction₂
    (fun p q => HasLog K (fun z => puncture q z / puncture p z)) _ _ _ b a
  · exact fun p m => (near_puncture k (U.outside m)).filter_mono nhdsWithin_le_nhds
  · intro p q r _ h _ f g
    exact (g.mul f).congr fun z m => div_mul_div_cancel₀ (puncture_ne m (U.outside h))
  intro p q _ _ f
  exact ((constant (one_ne_zero : (1 : ℂ) ≠ 0)).div f).congr
    fun z _ => by simp only [one_div,inv_div]

theorem far_puncture (n : y ≠ 0) (h : ∀ z ∈ K, ‖z‖ < ‖y‖) : HasLog K (puncture y) := by
  have l : HasLog K (fun z => 1 - z / y) := by
    apply near_one (by fun_prop)
    intro z m
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr n)).mpr (h z m)
  exact (l.mul (constant (neg_ne_zero.mpr n))).congr fun z _ => by
    simp only [puncture]
    field_simp
    ring

theorem exterior_log (k : IsCompact K) (U : Region K) (a : x ∈ U.points)
    (un : ¬ IsBounded U.points) : HasLog K (puncture x) := by
  obtain ⟨r,h⟩ := k.isBounded.subset_ball 0
  obtain ⟨y,b,t⟩ := U.far un (max r 0)
  have n : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) t)
  have l : HasLog K (puncture y) := far_puncture n fun z p => by
    simpa using (mem_ball.mp (h p)).trans ((le_max_left _ _).trans_lt t)
  exact ((same_region k.isClosed U a b).mul l).congr fun z m =>
    div_mul_cancel₀ _ (puncture_ne m (U.outside b))

end
end Xu.PlaneLog
