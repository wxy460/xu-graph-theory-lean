import XuGraph.Chapter01.PowerSpectrum
import XuGraph.Chapter01.MatrixWalks

namespace Xu.Spectrum
open Matrix Polynomial Finset
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V]

def liftNat (A : Matrix V V ℕ) : Matrix V V ℂ := (Nat.castRingHom ℂ).mapMatrix A

def characteristic (A : Matrix V V ℕ) := (liftNat A).charpoly

def IsRootOf (A : Matrix V V ℕ) (r : ℂ) := (characteristic A).IsRoot r

def spectrum (A : Matrix V V ℕ) := (characteristic A).roots

def J (V : Type*) : Matrix V V ℂ := Matrix.of fun _ _ => 1

theorem lift_entry (A : Matrix V V ℕ) (x y : V) : liftNat A x y = A x y := rfl

theorem lift_power (A : Matrix V V ℕ) (k : ℕ) (x y : V) :
    (liftNat A ^ k) x y = ((A ^ k) x y : ℂ) := by
  rw [liftNat,← map_pow]
  rfl

theorem mem_spectrum (A : Matrix V V ℕ) (z : ℂ) :
    z ∈ spectrum A ↔ IsRootOf A z :=
  mem_roots (liftNat A).charpoly_monic.ne_zero

theorem trace_roots (A : Matrix V V ℕ) [Nonempty V] :
    (spectrum A).sum = -(characteristic A).coeff (Fintype.card V - 1) := by
  rw [spectrum,characteristic,← Matrix.trace_eq_sum_roots_charpoly,trace_eq_neg_charpoly_coeff]

theorem constant_vector {A : Matrix V V ℕ} {d : ℕ} (reg : ∀ i, (∑ j, A i j) = d) (c : ℂ) :
    liftNat A *ᵥ (fun _ => c) = (d : ℂ) • (fun _ => c) := by
  funext i
  simp only [mulVec,dotProduct,lift_entry,← sum_mul,← Nat.cast_sum,reg,Pi.smul_apply,smul_eq_mul]

theorem regular_root [Nonempty V] {A : Matrix V V ℕ} {d : ℕ}
    (reg : ∀ i, (∑ j, A i j) = d) : (d : ℂ) ∈ spectrum A := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact eigen_root _ (v := fun _ => 1) (fun h => one_ne_zero (congrFun h x))
    (constant_vector reg 1)

omit [DecidableEq V] in
theorem vector_J (v : V → ℂ) : J V *ᵥ v = fun _ => ∑ i, v i := by
  ext
  simp [J,mulVec,dotProduct]

theorem scalar_J {A : Matrix V V ℕ} {d : ℕ} {r c : ℂ} {v : V → ℂ}
    (reg : ∀ i, (∑ j, A i j) = d) (ne : r ≠ d) (nz : v ≠ 0)
    (eig : liftNat A *ᵥ v = r • v) (eq : J V *ᵥ v = c • v) : c = 0 := by
  have h : liftNat A *ᵥ (J V *ᵥ v) = (d : ℂ) • (J V *ᵥ v) := by
    rw [vector_J,constant_vector reg]
  rw [eq,mulVec_smul,eig,smul_smul,smul_smul] at h
  have scalar : c * r = (d : ℂ) * c := smul_left_injective ℂ nz h
  rw [mul_comm (d : ℂ)] at scalar
  exact (mul_eq_mul_left_iff.mp scalar).resolve_left ne

theorem unique_term (s : Multiset ℂ) (d : ℂ) (t : ℂ → ℂ)
    (value : (s.map t).sum = t d) (nz : t d ≠ 0)
    (van : ∀ r ∈ s, r ≠ d → t r = 0) :
    ∃ u : Multiset ℂ, s = d ::ₘ u ∧ d ∉ u := by
  classical
  let u := s.filter (fun r => r ≠ d)
  have eq : Multiset.replicate (s.count d) d + u = s := by
    rw [← Multiset.filter_eq']
    exact Multiset.filter_add_not _ _
  have zero : (u.map t).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    obtain ⟨r,m,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨b,c⟩ := Multiset.mem_filter.mp m
    exact van _ b c
  rw [← eq,Multiset.map_add,Multiset.sum_add,zero,add_zero,Multiset.map_replicate,
    Multiset.sum_replicate,nsmul_eq_mul] at value
  have one : (s.count d : ℂ) = 1 := mul_right_cancel₀ nz (value.trans (one_mul _).symm)
  have count : s.count d = 1 := by exact_mod_cast one
  rw [count,Multiset.replicate_one] at eq
  exact ⟨u,by simpa using eq.symm,fun m => (Multiset.mem_filter.mp m).2 rfl⟩

theorem map_geometric (s : Multiset ℂ) (n : ℕ) :
    (s.map (fun r => ∑ i ∈ range n, r ^ i)).sum =
      ∑ i ∈ range n, (s.map fun r => r ^ i).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,Multiset.sum_map_add,ih]

theorem card_closed_walks [Fintype E] (D : DGraph V E) (k : ℕ) :
    (Nat.card (Σ x : V, D.ExactWalk k x x) : ℂ) =
      ((spectrum D.adjMatrix).map (fun r => r ^ k)).sum := by
  rw [spectrum,characteristic,← trace_power,Nat.card_sigma,Nat.cast_sum,Matrix.trace]
  exact sum_congr rfl fun x _ => by rw [diag_apply,lift_power,D.walk_count]

end
end Xu.Spectrum
