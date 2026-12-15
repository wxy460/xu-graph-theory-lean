import XuGraph.Chapter07.HSRank

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

variable {x y z : V} {p : Perm V}

theorem auto_shared (a : p ∈ group) (x y : V) : graph.shared x y = graph.shared (p x) (p y) := by
  apply card_equiv p
  intro z
  simp only [mem_filter,mem_univ,true_and]
  exact and_congr (a x z) (a y z)

theorem regular (x : V) : graph.valency x = 22 := by
  obtain ⟨g,h,rfl⟩ := member.mp (all_points x)
  rw [← degree]
  symm
  apply card_equiv g
  intro z
  simp only [mem_filter,mem_univ,true_and]
  exact (relGroup_mem.mp (sub h)) 0 z

theorem common (y : V) : graph.shared 0 y = #{z | linked 0 z = true ∧ linked y z = true} := by
  unfold UGraph.shared
  congr 1
  ext z
  simp [link]

theorem shared_first (h : graph.Adj 0 y) : graph.shared 0 y = 0 := by
  have m := (near _ _).mpr h
  rw [← rank_near] at m
  obtain ⟨p,a,rfl⟩ := member.mp m
  have t := auto_shared (sub a.1) 0 1
  rw [a.2 0 (by simp)] at t
  rw [← t,common]
  decide +kernel

theorem shared_second (j : y ≠ 0) (h : ¬graph.Adj 0 y) : graph.shared 0 y = 6 := by
  have m := (far _ _).mpr ⟨j,h⟩
  rw [← rank_far] at m
  obtain ⟨p,a,rfl⟩ := member.mp m
  have t := auto_shared (sub a.1) 0 23
  rw [a.2 0 (by simp)] at t
  rw [← t,common]
  decide +kernel

theorem parameters : graph.StrongParameters 22 0 6 := by
  refine ⟨UGraph.asGraph_simple raw,regular,?_,?_⟩
  · intro x y a
    obtain ⟨p,g,h⟩ := member.mp (act x 0)
    rw [auto_shared (sub g),h]
    apply shared_first
    rw [← h]
    exact ((relGroup_mem.mp (sub g)) x y).mp a
  intro x y n a
  obtain ⟨p,g,h⟩ := member.mp (act x 0)
  rw [auto_shared (sub g),h]
  apply shared_second
  · rw [← h]
    exact p.injective.ne n.symm
  rw [← h]
  exact mt ((relGroup_mem.mp (sub g)) x y).mpr a

theorem metric : graph.DistanceRegular := parameters.regular (by decide)

theorem pair (x y : V) (n : x ≠ y) :
    ∃ p ∈ simple, p x = 0 ∧ (p y = 1 ∨ p y = 23) := by
  obtain ⟨q,h,e⟩ := member.mp (act x 0)
  have s : q y ≠ 0 := e ▸ q.injective.ne n.symm
  rcases classify s with f|f
  · obtain ⟨p,a,b⟩ := member.mp f
    refine ⟨p⁻¹*q,simple.mul_mem (simple.inv_mem a.1) h,?_,Or.inl ?_⟩
    · rw [Perm.mul_apply,e,Perm.inv_eq_iff_eq,a.2 _ (by simp)]
    rw [Perm.mul_apply,Perm.inv_eq_iff_eq,b]
  obtain ⟨p,a,b⟩ := member.mp f
  refine ⟨p⁻¹*q,simple.mul_mem (simple.inv_mem a.1) h,?_,Or.inr ?_⟩
  · rw [Perm.mul_apply,e,Perm.inv_eq_iff_eq,a.2 _ (by simp)]
  rw [Perm.mul_apply,Perm.inv_eq_iff_eq,b]

end HigmanSims

end
end Xu
