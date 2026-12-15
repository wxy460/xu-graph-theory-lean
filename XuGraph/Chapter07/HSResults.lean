import XuGraph.Chapter07.HSSimple
import XuGraph.Chapter07.HSTriples

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

theorem degrees : graph.Regular 22 := fun x => (UGraph.valency_count parameters.simple x).symm.trans
  (regular x)

theorem edges : graph.size = 1100 := by
  have e := graph.handshaking
  simp only [degrees _,sum_const,card_univ,order,smul_eq_mul] at e
  omega

theorem diameter : graph.diameter = 2 := le_antisymm (parameters.small (by decide))
  ((parameters.two (x := 0) (y := 23) (by decide) (by decide) not023).symm.trans_le
    (Chain.distance_le_diameter _ _ _))

theorem distance_transitive : graph.DistanceTransitive := by
  refine ⟨parameters.connected (by decide),?_⟩
  intro x y u v d
  obtain ⟨p,g,i⟩ := member.mp (act x u)
  by_cases a : x = y
  · subst y
    have t : u = v := Chain.distance_zero.mp (d.symm.trans (Chain.distance_self _ _))
    exact ⟨⟨p,sub g⟩,i,i.trans t⟩
  have b : u ≠ v := by
    rintro rfl
    exact a (Chain.distance_zero.mp (d.trans (Chain.distance_self _ _)))
  obtain ⟨q,h,s,e⟩ := pair x y a
  obtain ⟨r,k,t,f⟩ := pair u v b
  have same : graph.Adj 0 (q y) ↔ graph.Adj 0 (r v) := by
    rw [← s,← (relGroup_mem.mp (sub h)) x y,s,← t,← (relGroup_mem.mp (sub k)) u v,
      ← UGraph.unit_iff parameters.simple,← UGraph.unit_iff parameters.simple,d]
  have eq : q y = r v := by
    rcases e with w|w <;> rcases f with j|j <;> rw [w,j] at same ⊢
    · exact False.elim (not023 (same.mp adj01))
    exact False.elim (not023 (same.mpr adj01))
  exact ⟨⟨r⁻¹*q,sub (simple.mul_mem (simple.inv_mem k) h)⟩,
    Perm.inv_eq_iff_eq.mpr (s.trans t.symm),Perm.inv_eq_iff_eq.mpr eq⟩

theorem result : graph.order = 100 ∧ graph.Regular 22 ∧ graph.StrongParameters 22 0 6 ∧
    Nat.card graph.pointGroup = 88704000 ∧ ¬IsSimpleGroup graph.pointGroup ∧
    ∃ N : Subgroup graph.pointGroup, N.index = 2 ∧ Nat.card N = 44352000 ∧ IsSimpleGroup N :=
  ⟨order,degrees,parameters,full_order,not_simple,even,index_two,even_size,higman_sims⟩

end HigmanSims

end
end Xu
