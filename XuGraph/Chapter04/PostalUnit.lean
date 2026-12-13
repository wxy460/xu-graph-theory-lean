import XuGraph.Chapter04.LightestShipments
import XuGraph.Chapter04.PostalCertificate

namespace Xu
open Finset
namespace DGraph
variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (D : DGraph V E)

theorem postal_unit (s : D.Strong) {w : E → ℝ} (pos : ∀ i, 0 < w i)
    {f : E ⊕ V ⊕ V → ℝ} (o : (D.postCosts w).Optimal f)
    (b : D.postalNet.IntegralFlow f) (one : D.postalNet.value f = 1) :
    ∃ x y, 0 < D.rho x ∧ D.rho y < 0 ∧ ∃ p : D.DirectedWalk x y, p.Simple ∧
      (∀ i, f (.inl i) = p.edges.count i) ∧ (D.postCosts w).cost f = p.pathWeight w := by
  have d : D.postalDemand = 1 := by exact_mod_cast (D.postal_max s o.1).1.symm.trans one
  choose n eq using fun i => b.2 (.inl i)
  obtain ⟨L,k,l,r,t⟩ := D.optimal_split s pos o n eq
  obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (k.trans d)
  refine ⟨q.start,q.stop,(D.imbalance_split _).2.1.mpr ?_,(D.imbalance_split _).2.2.mpr ?_,
    q.path,q.simple,?_,?_⟩
  · rw [← l];simp
  · rw [← r];simp
  · intro i
    rw [eq,← t];simp [cargo]
  rw [D.post_cost,Chain.pathWeight,Chain.count_weight]
  simp only [eq,← t,cargo,List.flatMap_cons,List.flatMap_nil,List.append_nil,nsmul_eq_mul]

end DGraph

namespace UnitDetour

def D : DGraph (Fin 2) (Fin 3) := ⟨inferInstance,![(0,1),(1,0),(1,0)]⟩
def n : Fin 3 → ℕ := ![2,1,0]

theorem plan : D.postalNet.IntegralFlow (D.postalPlan n) ∧
    D.postalNet.value (D.postalPlan n) = 1 ∧
    ¬∃ x y, ∃ p : D.DirectedWalk x y, p.Path ∧ ∀ i, p.edges.count i = n i := by
  have b : (D.postalCopies n).Balanced := by unfold DGraph.Balanced DGraph.BalancedAt; decide +kernel
  obtain ⟨a,k⟩ := D.flow_from_copies (fun _ => 1) b
  refine ⟨⟨⟨fun i => ⟨(a.1 i).1,?_⟩,a.2⟩,?_⟩,?_,?_⟩
  · rcases i with i|v|v
    · exact Nat.cast_le.mpr ((by decide : ∀ i, n i ≤ D.postalDemand+1) i)
    · exact le_rfl
    exact le_rfl
  · rintro (i|v|v)
    · exact ⟨n i,rfl⟩
    · exact ⟨D.shortage v,rfl⟩
    exact ⟨D.surplus v,rfl⟩
  · rw [show D.postalDemand = 1 by decide,Nat.cast_one] at k
    exact k
  rintro ⟨x,y,p,h,m⟩
  have le := List.nodup_iff_count_le_one.mp h.1 0
  rw [m] at le
  exact (show ¬ n 0 ≤ 1 by decide) le

end UnitDetour
end Xu
