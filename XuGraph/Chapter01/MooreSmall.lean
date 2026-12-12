import XuGraph.Chapter01.HoffmanSingleton
import XuGraph.Chapter01.DegreeDiameterMax
import XuGraph.Chapter01.Diameter
import XuGraph.Chapter01.WhitneySmall

namespace Xu
open Spectrum

theorem UGraph.Whitney.single_edge_moore :
    edgeOnly.Moore 1 2 ∧ edgeOnly.diameter = 1 := by
  have diam : edgeOnly.diameter = 1 := by
    apply Chain.diameter_one.mpr
    change ∀ x y, x ≠ y → ∃ e, edgeOnly.ends e = s(x,y)
    decide
  exact ⟨⟨⟨by decide,by rw [diam];norm_num⟩,by decide⟩,diam⟩

theorem UGraph.maximum_three_two : maximumOrder 3 2 = 10 := by
  exact (moore_maximum petersen petersen_moore).2.symm.trans petersen_counts.1

theorem UGraph.strict_moore_two (d : ℕ) (hd : 2 ≤ d)
    (ne : d ≠ 2) (nt : d ≠ 3) (ns : d ≠ 7) (nf : d ≠ 57) :
    maximumOrder d 2 ≤ d^2 := by
  by_cases empty : (orders d 2).Nonempty
  · obtain ⟨V,E,G,v,e,de,h,eq⟩ := maximum_mem empty
    have lt : maximumOrder d 2 < undirectedMoore d 2 := by
      refine lt_of_le_of_ne (order_bound (maximum_mem empty)) fun m => ?_
      have := G.hoffman_singleton ⟨h,eq.trans m⟩ hd
      omega
    have bound : undirectedMoore d 2 = d^2+1 := by
      have one : 1 ≤ d := by omega
      simp [undirectedMoore,Finset.sum_range_succ,add_comm 1 (d-1),Nat.sub_add_cancel one,
        pow_two,add_comm]
    omega
  rw [Set.not_nonempty_iff_eq_empty] at empty
  simp [maximumOrder,empty]

theorem petersen_spectrum :
    Spectrum.spectrum petersen.adjMatrix =
      (3 : ℂ) ::ₘ (Multiset.replicate 5 1 + Multiset.replicate 4 (-2)) := by
  obtain ⟨s,roots,ne⟩ := petersen.moore_two_principal petersen_moore (by decide)
  have vals (r) (m : r ∈ s) : r = 1 ∨ r = -2 := by
    have quad := petersen.moore_two_roots petersen_moore (by decide) (r := r)
      (by rw [roots];exact Multiset.mem_cons_of_mem m) (fun eq => ne (eq ▸ m))
    norm_num at quad
    have e : (r-1)*(r-(-2)) = 0 := by linear_combination quad
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp
  obtain ⟨t,u,eq⟩ := two_values s 1 (-2) vals
  rw [eq] at roots
  have count : (Spectrum.spectrum petersen.adjMatrix).card = petersen.order := root_count _
  rw [roots,Multiset.card_cons,Multiset.card_add,Multiset.card_replicate,
    Multiset.card_replicate,petersen_counts.1] at count
  have tr : (Spectrum.spectrum petersen.adjMatrix).sum = 0 := by
    rw [Spectrum.spectrum,characteristic,← Matrix.trace_eq_sum_roots_charpoly,Matrix.trace]
    simp only [Matrix.diag_apply,lift_entry,petersen.moore_two_diagonal petersen_moore
      (by decide),Nat.cast_zero,Finset.sum_const_zero]
  rw [roots,Multiset.sum_cons,Multiset.sum_add,Multiset.sum_replicate,
    Multiset.sum_replicate,nsmul_eq_mul,nsmul_eq_mul] at tr
  have c : (3:ℂ)+t = u*2 := by linear_combination tr
  have n : 3+t = u*2 := by exact_mod_cast c
  rw [show t = 5 by omega,show u = 4 by omega] at roots
  norm_num at roots ⊢
  exact roots

end Xu
