import XuGraph.Chapter01.GraphSpectrum

namespace Xu.DGraph
open Matrix Finset Spectrum ComplexConjugate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E)
  {d k : ℕ}

theorem moore_geometric (h : D.Moore d k) :
    ∑ i ∈ range (k+1), liftNat D.adjMatrix ^ i = J V := by
  have eq := congrArg (Nat.castRingHom ℂ).mapMatrix (D.moore_power_sum h)
  rw [map_sum] at eq
  simp only [map_pow] at eq
  refine eq.trans ?_
  ext
  simp [J]

theorem moore_spectral_equation (h : D.Moore d k) {r : ℂ}
    (m : r ∈ Spectrum.spectrum D.adjMatrix) (ne : r ≠ d) :
    ∑ i ∈ range (k+1), r ^ i = 0 := by
  obtain ⟨v,nz,eig⟩ := eigenpair (liftNat D.adjMatrix) m
  have reg (i) : ∑ j, D.adjMatrix i j = d := (D.adj_row i).trans (D.moore_regular h i).1
  apply scalar_J reg ne nz eig
  rw [← D.moore_geometric h,Matrix.sum_mulVec,Finset.sum_smul]
  exact sum_congr rfl fun i _ => power_vector _ eig i

theorem moore_principal (h : D.Moore d k) :
    ∃ s : Multiset ℂ, Spectrum.spectrum D.adjMatrix = (d:ℂ) ::ₘ s ∧ (d:ℂ) ∉ s := by
  let t := fun r : ℂ => ∑ i ∈ range (k+1), r ^ i
  have card : (Fintype.card V : ℂ) = t d := by
    have eq : Fintype.card V = ∑ i ∈ range (k+1), d ^ i := h.2
    unfold t
    rw [eq]
    simp
  refine unique_term _ _ t ?_ ?_ (fun _ m ne => D.moore_spectral_equation h m ne)
  · rw [← card]
    unfold t Spectrum.spectrum characteristic
    rw [map_geometric]
    simp_rw [← trace_power]
    rw [← Matrix.trace_sum,D.moore_geometric h]
    simp [J,Matrix.trace]
  rw [← card]
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr D.vertices).ne'

theorem moore_trace (h : D.Moore d k) {s : Multiset ℂ}
    (roots : Spectrum.spectrum D.adjMatrix = (d:ℂ) ::ₘ s)
    {i : ℕ} (pos : 0 < i) (le : i ≤ k) :
    (d:ℂ)^i + (s.map (fun r => r ^ i)).sum = 0 := by
  have value := trace_power (liftNat D.adjMatrix) i
  unfold Spectrum.spectrum characteristic at roots
  rw [roots,Multiset.map_cons,Multiset.sum_cons] at value
  rw [← value,Matrix.trace]
  apply sum_eq_zero
  intro x _
  rw [diag_apply,lift_power,D.moore_zero_diagonal h pos le,Nat.cast_zero]

theorem moore_conjugate (h : D.Moore d k) {r : ℂ}
    (m : r ∈ Spectrum.spectrum D.adjMatrix) (ne : r ≠ d) :
    conj r = r ^ k := by
  have pow : r ^ (k+1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,D.moore_spectral_equation h m ne,zero_mul]
  have norm := Complex.norm_eq_one_of_pow_eq_one pow (Nat.succ_ne_zero _)
  have left : conj r * r = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,norm,one_pow,Complex.ofReal_one]
  rw [pow_succ] at pow
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one left) (left.trans pow.symm)

theorem no_moore (hd : 2 ≤ d) (hk : 2 ≤ k) : ¬D.Moore d k := by
  intro h
  obtain ⟨s,roots,ne⟩ := D.moore_principal h
  have first := D.moore_trace h roots (i := 1) (by decide) (by omega)
  have last := D.moore_trace h roots (i := k) (by omega) le_rfl
  have eq : s.map (fun r => conj r) = s.map (fun r => r ^ k) := by
    refine Multiset.map_congr rfl fun r m => D.moore_conjugate h ?_ ?_
    · rw [roots]; exact Multiset.mem_cons_of_mem m
    exact fun e => ne (e ▸ m)
  simp only [pow_one,Multiset.map_id'] at first
  have c := congrArg (conj : ℂ → ℂ) first
  simp only [map_add,map_natCast,map_multiset_sum,map_zero,eq] at c
  have dk : (d:ℂ) = (d:ℂ)^k := add_right_cancel (c.trans last.symm)
  have impossible : d = d^k := by exact_mod_cast dk
  have gt : d < d^k := by
    simpa using pow_lt_pow_right₀ (show 1 < d from hd) (show 1 < k from hk)
  exact gt.ne impossible

end Xu.DGraph
