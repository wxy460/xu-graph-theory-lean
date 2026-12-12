import XuGraph.Chapter03.CommonFace
import Mathlib.Topology.UrysohnsLemma

namespace Xu
open Set Metric Bornology unitInterval
open Complex (exp)
noncomputable section

namespace PlaneLog

theorem bounded_ratio {K : Set ℂ} (k : IsClosed K) (U : Region K)
    (bd : IsBounded U.points) {x y : ℂ} (u : x ∈ U.points) (v : y ∉ K)
    (l : HasLog K (fun z => puncture x z / puncture y z)) : y ∈ U.points := by
  by_contra n
  have nz : ∀ z ∈ closure U.points, puncture y z ≠ 0 := by
    intro z h
    apply sub_ne_zero.mpr
    rintro rfl
    exact n (U.closure_out k h v)
  have e := local_obstruction k U bd u ((puncture_continuous y).continuousOn.inv₀ nz)
    (fun z m => inv_ne_zero (nz z m)) 1 (l.congr fun z _ => by simp [div_eq_mul_inv])
  contradiction

theorem ratio_iff {K : Set ℂ} (k : IsCompact K) (U : Region K)
    {x y : ℂ} (u : x ∈ U.points) (v : y ∉ K) :
    HasLog K (fun z => puncture x z / puncture y z) ↔ y ∈ U.points := by
  refine ⟨fun l => ?_,same_region k.isClosed _ u⟩
  by_cases a : IsBounded U.points
  · exact bounded_ratio k.isClosed U a u v l
  let W := Region.atPoint v
  have hw : y ∈ W.points := Region.contains _
  by_cases b : IsBounded W.points
  · have t : HasLog K (fun z => puncture y z / puncture x z) :=
      ((constant (a := 1) one_ne_zero).div l).congr fun z _ => by simp [one_div]
    have eq := U.eq_of_mem W u (bounded_ratio k.isClosed W b hw (U.outside u) t)
    rw [eq];exact hw
  rw [U.unique_exterior W k a b]
  exact hw

end PlaneLog

namespace UGraph.Representation
open PlaneLog
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)
  [Finite V] [Finite E] (e : E) (a b : I)

omit [Finite V] [Finite E] in
theorem remainder_sub : R.remainder e a b ⊆ R.carrier := by
  rw [← R.split_cover e a b]
  exact subset_union_right

theorem gap_log (lt : a < b) {f : ℂ → ℂ} {g : E → ℤ} (z : R.LogLift f g)
    (l : HasLog (R.others e) f) : HasLog (R.remainder e a b) f := by
  classical
  obtain ⟨w,cw,hw⟩ := l
  have dis : Disjoint (Iic a) (Ici b) := disjoint_left.mpr fun _ h m =>
    lt.not_ge (le_trans (mem_Ici.mp m) (mem_Iic.mp h))
  obtain ⟨u,u0,u1,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_Iic isClosed_Ici dis
  obtain ⟨_,q,_,c,r,_⟩ := z
  let start := w (R.point (R.first e)) - q e 0
  let stop := w (R.point (R.last e)) - q e 1
  let adj (t : I) := q e t + (start + (u t : ℂ) * (stop - start))
  have left (t : I) (h : t ≤ a) : adj t = q e t + start := by
    simp [adj,show u t = 0 from u0 h]
  have right (t : I) (h : b ≤ t) : adj t = q e t + stop := by
    simp [adj,show u t = 1 from u1 h]
  have ls : exp start = 1 := by
    unfold start
    rw [Complex.exp_sub,r,Path.source,
      hw _ (.inl (mem_range_self _)),div_self]
    rw [← (R.curve e).source,← r];exact Complex.exp_ne_zero _
  have lt' : exp stop = 1 := by
    unfold stop
    rw [Complex.exp_sub,r,Path.target,hw _ (.inl (mem_range_self _)),div_self]
    exact (by rw [← (R.curve e).target,← r];exact Complex.exp_ne_zero _)
  let Q (i : E) (t : I) := if i = e then adj t else w (R.curve i t)
  have con (i : E) : Continuous (Q i) := by
    by_cases h : i = e
    · subst i
      simp only [Q,if_true]
      unfold adj
      exact (c e).add (continuous_const.add ((Complex.continuous_ofReal.comp u.continuous).mul continuous_const))
    simp only [Q,if_neg h]
    exact cw.comp_continuous (R.curve i).continuous (R.in_others _ h)
  have s (i : E) : Q i 0 = w (R.point (R.first i)) := by
    by_cases h : i = e
    · subst i
      simp [Q,left _ (show (0 : I) ≤ a from bot_le),start]
    simp [Q,h]
  have t (i : E) : Q i 1 = w (R.point (R.last i)) := by
    by_cases h : i = e
    · subst i
      simp [Q,right _ (show b ≤ (1 : I) from le_top),stop]
    simp [Q,h]
  obtain ⟨L,d,lv,le⟩ := R.glue (w ∘ R.point) Q con s t
  refine ⟨L,d.mono (R.remainder_sub e a b),?_⟩
  rintro x ((⟨v,rfl⟩|m)|⟨t,m,rfl⟩)
  · rw [lv]
    exact hw _ (.inl (mem_range_self _))
  · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp m
    rw [le,show Q i.val t = _ from if_neg i.property]
    exact hw _ (R.in_others _ i.property t)
  rw [le,show Q e t = adj t from if_pos rfl]
  rcases m with l|l
  · rw [left _ l,Complex.exp_add,ls,mul_one,r]
  rw [right _ l,Complex.exp_add,lt',mul_one,r]

end UGraph.Representation
end
end Xu
