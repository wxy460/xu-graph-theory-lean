import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic.Linarith

namespace Xu.Frobenius
open Finset

def sums (S : Set ℕ) := AddSubmonoid.closure S

def Tail (S : Set ℕ) (c : ℕ) := ∀ m ≥ c, m ∈ sums S

noncomputable def conductor (S : Set ℕ) := sInf {c | Tail S c}

variable {S : Set ℕ} {m n : ℕ}

theorem represented (s : Finset ℕ) :
    n ∈ sums s ↔ ∃ f : ℕ → ℕ, ∑ a ∈ s, f a * a = n := by
  constructor
  · intro h
    obtain ⟨f,_,eq⟩ := AddSubmonoid.mem_closure_finset.mp h
    exact ⟨f,by simpa only [smul_eq_mul] using eq⟩
  rintro ⟨f,rfl⟩
  apply AddSubmonoid.sum_mem
  intro a ha
  simpa only [smul_eq_mul] using (sums s).nsmul_mem
    (AddSubmonoid.subset_closure (s := (s:Set ℕ)) ha) (f a)

theorem schur (g : Nat.setGcd S = 1) : ∃ n, 0 < n ∧ Tail S n := by
  obtain ⟨a,le⟩ := Nat.exists_mem_closure_of_ge S
  exact ⟨a+1,Nat.succ_pos _,fun m hm => le m (by omega) (g.symm ▸ one_dvd m)⟩

theorem tail_iff : (∃ n, Tail S n) ↔ Nat.setGcd S = 1 := by
  constructor
  · rintro ⟨n,h⟩
    have a := Nat.setGcd_dvd_of_mem_closure (h n le_rfl)
    have b := Nat.setGcd_dvd_of_mem_closure (h (n+1) (by omega))
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right a).mpr b)
  intro g
  obtain ⟨n,_,h⟩ := schur g
  exact ⟨n,h⟩

theorem conductor_tail (g : Nat.setGcd S = 1) : Tail S (conductor S) :=
  Nat.sInf_mem (tail_iff.mpr g : {c | Tail S c}.Nonempty)

theorem conductor_le (h : Tail S m) : conductor S ≤ m :=
  Nat.sInf_le (show m ∈ {c | Tail S c} from h)

theorem largest_gap (gap : FrobeniusNumber m S) : conductor S = m+1 := by
  obtain ⟨out,all⟩ := frobeniusNumber_iff.mp gap
  have t : Tail S (m+1) := fun k hk => all _ hk
  refine le_antisymm (conductor_le t) (Nat.succ_le_of_lt (lt_of_not_ge ?_))
  exact fun le => out (conductor_tail (tail_iff.mp ⟨_,t⟩) m le)

theorem one_conductor (one : 1 ∈ S) : conductor S = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply conductor_le
  intro m _
  simpa using (sums S).nsmul_mem (AddSubmonoid.subset_closure one) m

theorem pair (cop : m.Coprime n) (pm : 0 < m) (pn : 0 < n) :
    conductor {m,n} = (m-1)*(n-1) := by
  by_cases e : m = 1
  · subst m;rw [one_conductor (by simp)];simp
  by_cases f : n = 1
  · subst n;rw [one_conductor (by simp)];simp
  rw [largest_gap (frobeniusNumber_pair cop (by omega) (by omega))]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [show a+2-1=a+1 by omega,show b+2-1=b+1 by omega]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

theorem missing_pair (cop : m.Coprime n) (pm : 1 < m) (pn : 1 < n) :
    m*n-m-n ∉ sums {m,n} :=
  (frobeniusNumber_iff.mp (frobeniusNumber_pair cop pm pn)).1

theorem pair_identity (pm : 1 < m) (pn : 1 < n) (a b : ℕ)
    (eq : a*m+b*n = (m-1)*(n-1)-1) : (a+1)*m+b*n = (m-1)*n := by
  have t : n-1 + 1 = n := by omega
  have h := congrArg ((m-1)*·) t
  simp only [mul_add,mul_one] at h
  rw [add_mul,one_mul]
  have big : 0 < (m-1)*(n-1) := by exact Nat.mul_pos (by omega) (by omega)
  omega

end Xu.Frobenius
