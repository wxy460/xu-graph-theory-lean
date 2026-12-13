import XuGraph.Chapter04.SliceAlign
import Mathlib.Tactic.FunProp

namespace Xu.Dissection
open Set Filter
open scoped Topology
noncomputable section
variable {E : Type*} [Finite E]

theorem on_ray {S : E → Set ℝ} (hc : ∀ i, IsClosed (S i)) {a : ℝ} (ha : 0 < a)
    (h : ∀ t, 0 < t → t < a → ∃ i, t ∈ S i) :
    ∃ i, (0 : ℝ) ∈ S i ∧ ∃ t ∈ S i, 0 < t ∧ t < a := by
  let T := ⋃ i : {i // (0 : ℝ) ∉ S i}, S i.val
  have o : IsClosed T := isClosed_iUnion_of_finite fun i => hc i
  have n : (0 : ℝ) ∉ T := fun b => by
    obtain ⟨i,k⟩ := mem_iUnion.mp b
    exact i.property k
  obtain ⟨t,⟨v,w⟩,k⟩ := right_mem (o.isOpen_compl.inter isOpen_Iio)
    (show (0 : ℝ) ∈ Tᶜ ∩ Iio a from ⟨n,ha⟩)
  obtain ⟨i,m⟩ := h t k w
  refine ⟨i,?_,t,m,k,w⟩
  by_contra q
  exact v (mem_iUnion.mpr ⟨⟨i,q⟩,m⟩)

theorem on_path {P : Type*} [TopologicalSpace P] {S : E → Set P}
    (hc : ∀ i, IsClosed (S i)) {f : ℝ → P} (cf : Continuous f) {a : ℝ} (ha : 0 < a)
    (h : ∀ t, 0 < t → t < a → ∃ i, f t ∈ S i) :
    ∃ i, f 0 ∈ S i ∧ ∃ t, f t ∈ S i ∧ 0 < t ∧ t < a :=
  on_ray (S := fun i => f ⁻¹' S i) (fun i => (hc i).preimage cf) ha h

end
end Xu.Dissection
