import XuGraph.Chapter07.HSPaths
import XuGraph.Chapter07.HSUpper

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

theorem lower {K : Team} (h : Contains K) : 44352000 ≤ Nat.card K := by
  have start : 1 ≤ Nat.card (anchors K [9,4,3,2,1,0]) := Nat.card_pos
  have s5 := lower_step h _ _ _ _ reached5 start
  have s4 := lower_step h _ _ _ _ reached4 s5
  have s3 := lower_step h _ _ _ _ reached3 s4
  have s2 := lower_step h _ _ _ _ reached2 s3
  have s1 := lower_step h _ _ _ _ reached1 s2
  have s0 := lower_step h _ _ _ _ reached0 s1
  rw [base] at s0
  exact s0

theorem full_order : Nat.card group = 88704000 := by
  rw [← twice]
  exact le_antisymm (twice.trans_le upper) (Nat.mul_le_mul_left 2 (lower contains))

theorem even_order : Nat.card simple = 44352000 :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (twice.trans full_order)

theorem even_size : Nat.card even = 44352000 := even_card.symm.trans even_order

theorem sufficient {K : Team} (h : Contains K) (a : K ≤ simple) : K = simple :=
  Subgroup.eq_of_le_of_card_ge a (even_order.trans_le (lower h))

theorem all_points (x : V) : x ∈ orbit simple 0 := by
  have a := reached contains [] 0 paths0
  rw [base] at a
  have e : run [] 0 paths0 = univ := eq_univ_of_card _ (reached0.trans order.symm)
  exact a (by rw [e];exact mem_univ _)

theorem act (x y : V) : y ∈ orbit simple x := by
  obtain ⟨p,h,m⟩ := member.mp (all_points x)
  obtain ⟨q,k,n⟩ := member.mp (all_points y)
  refine member.mpr ⟨q*p⁻¹,simple.mul_mem k (simple.inv_mem h),?_⟩
  rw [Perm.mul_apply,Perm.inv_eq_iff_eq.mpr m.symm,n]

theorem vertex_transitive : PointTransitive graph.Adj := by
  intro x y
  obtain ⟨g,h,e⟩ := member.mp (act x y)
  exact ⟨⟨g,(simple_iff.mp h).1⟩,e⟩

end HigmanSims

end
end Xu
