import XuGraph.Chapter04.PostalImbalance
import XuGraph.Chapter04.InfiniteCaps

namespace Xu.DGraph
open Finset
noncomputable section
variable {V E : Type*} (D : DGraph V E)

def postalGraph : DGraph (V ⊕ Bool) (E ⊕ V ⊕ V) :=
  ⟨⟨.inr false⟩,Sum.elim (fun i => (.inl (D.tail i),.inl (D.head i)))
    (Sum.elim (fun x => (.inr false,.inl x)) (fun y => (.inl y,.inr true)))⟩

theorem postal_connected : D.postalGraph.Connected := by
  have all (v : V ⊕ Bool) : D.postalGraph.related.r (.inr false) v := by
    match v with
    | .inl v => exact .single (.inl ⟨.inr (.inl v),rfl⟩)
    | .inr false => exact .refl
    | .inr true =>
      obtain ⟨z⟩ := D.vertices
      exact .head (b := .inl z) (.inl ⟨.inr (.inl z),rfl⟩) (.single (.inl ⟨.inr (.inr z),rfl⟩))
  exact fun x y => D.postalGraph.related.trans (D.postalGraph.related.symm (all x)) (all y)

variable [Fintype E] [DecidableEq V] [Fintype V]

def postalNet : CapacityNetwork (V ⊕ Bool) (E ⊕ V ⊕ V) :=
  ⟨⟨D.postalGraph,D.postal_connected,.inr false,.inr true,by simp,
    Sum.elim (fun _ => ↑(D.postalDemand + 1)) (Sum.elim
      (fun v => ↑(D.shortage v)) (fun v => ↑(D.surplus v)))⟩,
    by rintro (_|_|_) <;> exact Nat.cast_nonneg _⟩

def postCosts (w : E → ℝ) : CostNetwork (V ⊕ Bool) (E ⊕ V ⊕ V) :=
  ⟨D.postalNet,Sum.elim w (fun _ => 0)⟩

def startPost : D.postalNet.Cut := ⟨{.inr false},rfl,by simp [postalNet]⟩
def endPost : D.postalNet.Cut := ⟨{.inr true}ᶜ,by simp [postalNet],fun h => h rfl⟩

def internalArcs (V E : Type*) : Set (E ⊕ V ⊕ V) := Set.range Sum.inl

def extendPost (f : E → ℝ) : E ⊕ V ⊕ V → ℝ :=
  Sum.elim f (Sum.elim (fun v => ↑(D.shortage v)) (fun v => ↑(D.surplus v)))

theorem postal_integral : D.postalNet.Integral := by
  rintro (e|x|y)
  · exact ⟨D.postalDemand + 1,rfl⟩
  · exact ⟨D.shortage x,rfl⟩
  exact ⟨D.surplus y,rfl⟩

theorem postal_conservation (f : E ⊕ V ⊕ V → ℝ) (v : V) :
    D.postalNet.net f (.inl v) =
      D.divergence (f ∘ Sum.inl) v - f (.inr (.inl v)) + f (.inr (.inr v)) := by
  rw [CapacityNetwork.net,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [postalNet,postalGraph,head,tail,divergence,sum_sub_distrib]
  ring

theorem post_value (f : E ⊕ V ⊕ V → ℝ) :
    D.postalNet.value f = ∑ v, f (.inr (.inl v)) := by
  rw [CapacityNetwork.value,CapacityNetwork.net,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [postalNet,postalGraph,head,tail]

theorem post_cost (w : E → ℝ) (f : E ⊕ V ⊕ V → ℝ) :
    (D.postCosts w).cost f = ∑ i, f (.inl i) * w i := by
  rw [CostNetwork.cost,Fintype.sum_sum_type]
  simp [postCosts]

theorem flow_from_copies (w : E → ℝ) {n : E → ℕ} (b : (D.postalCopies n).Balanced) :
    (D.postCosts w).Admissible (internalArcs V E) (D.extendPost fun i => ↑(n i)) ∧
      D.postalNet.value (D.extendPost fun i => ↑(n i)) = D.postalDemand := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (e|v|v)
    · exact ⟨Nat.cast_nonneg _,fun h => (h ⟨e,rfl⟩).elim⟩
    · exact ⟨Nat.cast_nonneg _,fun _ => le_rfl⟩
    exact ⟨Nat.cast_nonneg _,fun _ => le_rfl⟩
  · rintro (v|_|_) l r
    · rw [postCosts]
      change D.postalNet.net _ _ = 0
      rw [D.postal_conservation]
      change D.divergence (fun i => (n i : ℝ)) v - ↑(D.shortage v) + ↑(D.surplus v) = 0
      rw [(D.balanced_copies_iff n).mp b]
      ring
    · exact (l rfl).elim
    exact (r rfl).elim
  rw [D.post_value]
  simp [extendPost,postalDemand]

end
end Xu.DGraph
