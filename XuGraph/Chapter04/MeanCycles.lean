import XuGraph.Chapter04.TightArcs

namespace Xu.CostNetwork
open Finset
variable {V E : Type*} (C : CostNetwork V E) {x y : V} {f : E → ℝ}

noncomputable def mean (p : C.walk x x) := C.charge p / (p.length : ℝ)

def LeastMean (f : E → ℝ) (p : C.walk x x) :=
  C.AugmentingCycle f p ∧ C.charge p < 0 ∧
    ∀ ⦃z⦄ (q : C.walk z z), C.AugmentingCycle f q → C.mean p ≤ C.mean q

theorem mean_neg {p : C.walk x x} (a : C.LeastMean f p) : C.mean p < 0 :=
  div_neg_of_neg_of_pos a.2.1 (Nat.cast_pos.mpr a.1.1)

theorem shift_iff {p : C.walk x x} (l : 0 < p.length) (r : ℝ) :
    0 ≤ p.pathWeight (C.shifted (-r)) ↔ r ≤ C.mean p := by
  rw [C.shift_weight,mean,le_div_iff₀ (Nat.cast_pos.mpr l)]
  constructor <;> intro u <;> linarith

theorem shift_zero {p : C.walk x x} (l : 0 < p.length) :
    p.pathWeight (C.shifted (-C.mean p)) = 0 := by
  rw [C.shift_weight,mean,mul_neg,mul_div_cancel₀ _ (Nat.cast_pos.mpr l : (0:ℝ) < _).ne']
  simp

variable [Fintype E]

theorem finite_means :
    {r | ∃ z, ∃ q : C.walk z z, q.Trail ∧ C.mean q = r}.Finite := by
  classical
  refine (Set.finite_range (fun s : Finset (E × Bool) => (∑ i ∈ s, C.rate i) / (s.card : ℝ))).subset ?_
  rintro _ ⟨z,q,t,rfl⟩
  exact ⟨q.edges.toFinset,by dsimp only; rw [List.sum_toFinset _ t,List.toFinset_card_of_nodup t];rfl⟩

theorem least_mean_exists (b : C.Profitable f) :
    ∃ x, ∃ p : C.walk x x, C.LeastMean f p := by
  obtain ⟨z,q,a,l⟩ := b
  let S := {r | ∃ v, ∃ p : C.walk v v, C.AugmentingCycle f p ∧ C.mean p = r}
  have fin : S.Finite := C.finite_means.subset (by
    rintro _ ⟨v,p,g,rfl⟩;exact ⟨v,p,List.Nodup.of_map _ g.2.1.1,rfl⟩)
  obtain ⟨_,⟨v,p,g,rfl⟩,m⟩ := fin.exists_minimal (show S.Nonempty from ⟨_,z,q,a,rfl⟩)
  have le : ∀ ⦃u⦄ (r : C.walk u u), C.AugmentingCycle f r → C.mean p ≤ C.mean r :=
    fun u r b => le_of_not_gt fun k => k.not_ge (m ⟨u,r,b,rfl⟩ k.le)
  have h : C.mean p < 0 := (le q a).trans_lt (div_neg_of_neg_of_pos l (Nat.cast_pos.mpr a.1))
  rw [mean,div_lt_iff₀ (Nat.cast_pos.mpr g.1),zero_mul] at h
  exact ⟨v,p,g,h,le⟩

theorem shifted_prices {p : C.walk x x} (a : C.LeastMean f p) :
    ∃ π, C.Feasible (-C.mean p) π f := by
  apply C.net.graph.paired.potential_of_conservative
  intro z q u t
  by_contra! bad
  have k := mul_nonneg (Nat.cast_nonneg (α := ℝ) q.length) (neg_nonneg.mpr (C.mean_neg a).le)
  have neg : C.charge q < 0 := by rw [C.shift_weight] at bad; linarith
  obtain ⟨l,s⟩ := C.negative_projects t neg
  exact bad.not_ge ((C.shift_iff l _).mpr (a.2.2 q ⟨l,s,u⟩))

end Xu.CostNetwork
