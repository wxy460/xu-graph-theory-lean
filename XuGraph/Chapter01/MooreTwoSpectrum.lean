import XuGraph.Chapter01.MooreTwoMatrix

namespace Xu
open Matrix Finset Spectrum

namespace Spectrum
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem quadratic_trace (A : Matrix V V ℂ) (c : ℂ) :
    (A.charpoly.roots.map (fun r => r^2+r-c)).sum = (A^2 + A - c • (1 : Matrix V V ℂ)).trace := by
  rw [Multiset.sum_map_sub,Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,
    root_count,Multiset.map_id',nsmul_eq_mul,← trace_power,← trace_eq_sum_roots_charpoly,
    trace_sub,trace_add,trace_smul,trace_one,smul_eq_mul,mul_comm c]

theorem two_values (s : Multiset ℂ) (a b : ℂ) (h : ∀ r ∈ s, r = a ∨ r = b) :
    ∃ t u : ℕ, s = Multiset.replicate t a + Multiset.replicate u b := by
  classical
  let m := s.filter (fun r => r ≠ a)
  have eq : m.map (fun r => r) = m.map (fun _ => b) := by
    refine Multiset.map_congr rfl fun r hr => ?_
    obtain ⟨mem,ne⟩ := Multiset.mem_filter.mp hr
    exact (h r mem).resolve_left ne
  rw [Multiset.map_id',Multiset.map_const'] at eq
  refine ⟨s.count a,m.card,?_⟩
  rw [← eq,← Multiset.filter_eq']
  exact (Multiset.filter_add_not _ _).symm

end Spectrum

namespace UGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (G : UGraph V E) {d : ℕ}

theorem moore_two_roots (h : G.Moore d 2) (hd : 1 ≤ d) {r : ℂ}
    (mem : r ∈ Spectrum.spectrum G.adjMatrix) (ne : r ≠ d) :
    r^2 + r - ((d:ℂ)-1) = 0 := by
  obtain ⟨v,nz,eig⟩ := eigenpair (liftNat G.adjMatrix) mem
  have reg (i) : ∑ j, G.adjMatrix i j = d := (G.adj_row i).trans (G.moore_two_regular h hd i)
  apply scalar_J reg ne nz eig
  rw [← G.moore_two_matrix h hd,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,
    power_vector _ eig,eig,← add_smul,← sub_smul]

theorem moore_two_principal (h : G.Moore d 2) (hd : 1 ≤ d) :
    ∃ s : Multiset ℂ, Spectrum.spectrum G.adjMatrix = (d:ℂ) ::ₘ s ∧ (d:ℂ) ∉ s := by
  let t := fun r : ℂ => r^2 + r - ((d:ℂ)-1)
  have card : (Fintype.card V : ℂ) = t d := by
    rw [G.moore_two_order h hd]
    unfold t
    push_cast
    ring
  refine unique_term _ _ t ?_ ?_ (fun _ m ne => G.moore_two_roots h hd m ne)
  · rw [← card]
    unfold t Spectrum.spectrum characteristic
    rw [quadratic_trace,G.moore_two_matrix h hd]
    simp [J,Matrix.trace]
  rw [← card]
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr G.vertices).ne'

theorem moore_two_spectrum (h : G.Moore d 2) (hd : 1 ≤ d) :
    ∃ (a : ℂ) (t u : ℕ), Spectrum.spectrum G.adjMatrix =
      (d:ℂ) ::ₘ (Multiset.replicate t a + Multiset.replicate u (-a-1)) ∧
      t + u = d^2 ∧ a^2 + a - ((d:ℂ)-1) = 0 ∧ (d:ℂ) + t*a + u*(-a-1) = 0 := by
  obtain ⟨s,roots,ne⟩ := G.moore_two_principal h hd
  have quad (r) (m : r ∈ s) : r^2 + r - ((d:ℂ)-1) = 0 := by
    apply G.moore_two_roots h hd
    · rw [roots]; exact Multiset.mem_cons_of_mem m
    exact fun eq => ne (eq ▸ m)
  have count : (Spectrum.spectrum G.adjMatrix).card = Fintype.card V := root_count _
  rw [roots,Multiset.card_cons,G.moore_two_order h hd] at count
  obtain ⟨a,ma⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < s.card by rw [Nat.succ.inj count];positivity)
  have split (r) (m : r ∈ s) : r = a ∨ r = -a-1 := by
    have eq : (r-a)*(r+a+1) = 0 := by
      linear_combination quad r m - quad a ma
    rcases mul_eq_zero.mp eq with e | e
    · exact .inl (sub_eq_zero.mp e)
    right
    linear_combination e
  obtain ⟨t,u,eq⟩ := two_values s a (-a-1) split
  rw [eq,Multiset.card_add,Multiset.card_replicate,Multiset.card_replicate] at count
  rw [eq] at roots
  refine ⟨a,t,u,roots,Nat.succ.inj count,quad a ma,?_⟩
  have tr : (Spectrum.spectrum G.adjMatrix).sum = 0 := by
    rw [Spectrum.spectrum,characteristic,← Matrix.trace_eq_sum_roots_charpoly,Matrix.trace]
    simp only [diag_apply,lift_entry,G.moore_two_diagonal h hd,Nat.cast_zero,sum_const_zero]
  rw [roots,Multiset.sum_cons,Multiset.sum_add,Multiset.sum_replicate,Multiset.sum_replicate,
    nsmul_eq_mul,nsmul_eq_mul,← add_assoc] at tr
  exact tr

end UGraph
end Xu
