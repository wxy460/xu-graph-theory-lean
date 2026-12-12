import XuGraph.Chapter01.CompleteSpectrum

namespace Xu
open Matrix Spectrum

namespace Spectrum

theorem cubic_spectrum {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ)
    (c : ℂ) (nc : c ≠ 0) (cube : A^3 = c^2 • A) (tr : A.trace = 0)
    (sq : (A^2).trace = 2*c^2) :
    A.charpoly.roots = c ::ₘ (-c) ::ₘ Multiset.replicate (Fintype.card V - 2) 0 := by
  have roots (r) (m : r ∈ A.charpoly.roots) : r = 0 ∨ r = c ∨ r = -c := by
    obtain ⟨v,nz,eig⟩ := eigenpair _ m
    have val := power_vector _ eig 3
    rw [cube,smul_mulVec,eig,smul_smul] at val
    have e := smul_left_injective ℂ nz val
    have eq : r*(r^2-c^2) = 0 := by linear_combination -e
    exact (mul_eq_zero.mp eq).imp_right fun h => sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h)
  have isolate (b : ℂ) (hb : b^2 = c^2) (ne : b ≠ 0)
      (van : ∀ r ∈ A.charpoly.roots, r ≠ b → r = 0 ∨ r = -b) :
      ∃ s, A.charpoly.roots = b ::ₘ s ∧ b ∉ s := by
    refine unique_term _ b (fun r => r^2+b*r) ?_ ?_ ?_
    · rw [Multiset.sum_map_add,← trace_power,sq,Multiset.sum_map_mul_left,Multiset.map_id',
        ← trace_eq_sum_roots_charpoly,tr,mul_zero,add_zero,← hb]
      ring
    · change b^2+b*b ≠ 0
      rw [← pow_two,← two_mul];exact mul_ne_zero two_ne_zero (pow_ne_zero _ ne)
    intro r m diff
    rcases van _ m diff with rfl|rfl <;> ring
  obtain ⟨s,hs,ns⟩ := isolate c rfl nc fun r m ne =>
    (roots _ m).imp_right (fun e => e.resolve_left ne)
  obtain ⟨u,hu,nu⟩ := isolate (-c) (neg_sq _) (neg_ne_zero.mpr nc) fun r m ne => by
    rw [neg_neg]
    exact (roots _ m).imp_right fun e => e.resolve_right ne
  have ne : -c ≠ c := by intro eq;apply nc;linear_combination -eq/2
  have neg : -c ∈ s := by
    have m : -c ∈ A.charpoly.roots := by rw [hu];exact Multiset.mem_cons_self _ _
    rw [hs,Multiset.mem_cons] at m
    exact m.resolve_left ne
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem neg
  have same : u = c ::ₘ v := by
    rw [Multiset.cons_swap] at hs
    exact (Multiset.cons_inj_right _).mp (hu.symm.trans hs)
  rw [same] at nu
  rw [hs]
  congr 2
  apply Multiset.eq_replicate.mpr
  have count := root_count A
  rw [hs,Multiset.card_cons,Multiset.card_cons] at count
  refine ⟨by omega,fun r m => ?_⟩
  refine (roots _ (by rw [hs];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem m))).resolve_right ?_
  rintro (rfl|eq)
  · exact ns (Multiset.mem_cons_of_mem m)
  exact nu (Multiset.mem_cons_of_mem (eq ▸ m))

end Spectrum

namespace UGraph
variable (V W : Type*) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
  [DecidableEq V] [DecidableEq W]

theorem biclique_cube :
    (liftNat (completeBipartite V W).adjMatrix)^3 =
      ((Fintype.card V:ℂ) * Fintype.card W) • liftNat (completeBipartite V W).adjMatrix := by
  ext x y
  rw [pow_succ,pow_two]
  cases x <;> cases y <;>
    simp [Matrix.mul_apply,Fintype.sum_sum_type,biclique_matrix,mul_comm]

theorem biclique_spectrum :
    Spectrum.spectrum (completeBipartite V W).adjMatrix =
      (Real.sqrt (Fintype.card V * (Fintype.card W:ℝ)) : ℂ) ::ₘ
        (-(Real.sqrt (Fintype.card V * (Fintype.card W:ℝ)) : ℂ)) ::ₘ
        Multiset.replicate (Fintype.card V + Fintype.card W - 2) 0 := by
  have eq : (Real.sqrt (Fintype.card V * (Fintype.card W:ℝ)) : ℂ)^2 =
      (Fintype.card V:ℂ) * Fintype.card W := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [← Fintype.card_sum]
  apply cubic_spectrum
  · exact fun z => (show (Fintype.card V:ℂ) * Fintype.card W ≠ 0 by simp)
      (by rw [← eq,z];norm_num)
  · rw [eq,biclique_cube]
  · simp [Matrix.trace,Fintype.sum_sum_type,biclique_matrix]
  rw [eq,pow_two]
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_sum_type,biclique_matrix]
  ring

end UGraph
end Xu
