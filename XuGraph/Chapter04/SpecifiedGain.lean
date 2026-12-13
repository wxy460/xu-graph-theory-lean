import XuGraph.Chapter04.FlowIterations

namespace Xu.CapacityNetwork
open scoped Classical
variable {V E : Type*} (N : CapacityNetwork V E) {f : E → ℝ}
  {e : E} {p : N.Route} {s : ℝ}

theorem step_of_residuals (simplicity : p.Simple) (pos : 0 < s)
    (lower : ∀ a ∈ p.edges, s ≤ N.residual f a)
    (w : ∃ a ∈ p.edges, N.residual f a = s) :
    N.Augmenting f p ∧ N.bottleneck f p = s := by
  obtain ⟨a,i,h⟩ := w
  obtain ⟨b,j,k⟩ := N.bottleneck_attained f p
  exact ⟨⟨simplicity,fun e m => pos.trans_le (lower e m)⟩,
    le_antisymm ((N.bottleneck_le f p a i).trans h.le) ((lower b j).trans k.le)⟩

theorem augment_le_add (a : N.Augmenting f p) (e : E) :
    N.augment f p e ≤ f e + N.bottleneck f p := by
  have z := N.bottleneck_pos a
  unfold augment adjust
  split_ifs <;> linarith

theorem forward_update (i : (e,false) ∈ p.edges) (j : (e,true) ∉ p.edges)
    (b : N.bottleneck f p = s) :
    N.residual (N.augment f p) (e,false) = N.residual f (e,false) - s := by
  simp [augment,residual,adjust,b,i,j,sub_add_eq_sub_sub]

theorem backward_update (i : (e,true) ∈ p.edges) (j : (e,false) ∉ p.edges)
    (b : N.bottleneck f p = s) :
    N.residual (N.augment f p) (e,false) = N.residual f (e,false) + s := by
  simp [augment,residual,adjust,b,i,j,sub_sub_eq_add_sub]
  ring

end Xu.CapacityNetwork
