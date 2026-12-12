import XuGraph.Chapter01.MooreTwoSpectrum

namespace Xu
namespace HoffmanSingleton

variable {d t u : ℕ} {a : ℂ}

theorem trace_relations (n : t+u = d^2)
    (quad : a^2+a-((d:ℂ)-1) = 0) (tr : (d:ℂ)+t*a+u*(-a-1) = 0) :
    (2*a+1)^2 = 4*(d:ℂ)-3 ∧ (2*(t:ℂ)-d^2)*(2*a+1) = (d:ℂ)^2-2*d := by
  have nc : (t:ℂ)+u = (d:ℂ)^2 := by exact_mod_cast n
  constructor
  · linear_combination 4*quad
  linear_combination 2*tr + (2*a+2)*nc

theorem equal_multiplicities (hd : 2 ≤ d) (n : t+u = d^2)
    (tr : (d:ℂ)+t*a+u*(-a-1) = 0) (eq : t = u) :
    (d:ℂ) - (d:ℂ)^2/2 = 0 ∧ d = 2 := by
  subst u
  have nc : (t:ℂ)+t = (d:ℂ)^2 := by exact_mod_cast n
  have val : (d:ℂ) - (d:ℂ)^2/2 = 0 := by linear_combination tr + nc/2
  have sq : (d:ℂ)^2 = 2*d := by linear_combination -2*val
  have ds : d^2 = 2*d := by exact_mod_cast sq
  exact ⟨val,by nlinarith⟩

theorem integral_of_rational_square {x : ℂ} {q : ℚ} {n : ℤ}
    (rat : x = (q:ℂ)) (sq : x^2 = (n:ℂ)) : ∃ s : ℤ, x = (s:ℂ) := by
  have ns : IsSquare n := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨q,Rat.cast_injective (α := ℂ) ?_⟩
    push_cast
    rw [← rat,← sq,pow_two]
  obtain ⟨s,rfl⟩ := ns
  rw [Int.cast_mul,← pow_two] at sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact ⟨s,e⟩
  exact ⟨-s,by rw [Int.cast_neg,e]⟩

theorem unequal_multiplicities (n : t+u = d^2)
    (quad : a^2+a-((d:ℂ)-1) = 0) (tr : (d:ℂ)+t*a+u*(-a-1) = 0) (ne : t ≠ u) :
    ∃ s : ℤ, (2*a+1) = (s:ℂ) ∧ s^2 = 4*(d:ℤ)-3 ∧
      (2*(t:ℤ)-d^2)*s = (d:ℤ)^2-2*d := by
  obtain ⟨sq,eq⟩ := trace_relations n quad tr
  have nz : 2*(t:ℂ)-(d:ℂ)^2 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show 2*t ≠ d^2 by omega))
  let q := ((d:ℚ)^2-2*d)/(2*t-(d:ℚ)^2)
  have rat : 2*a+1 = (q:ℂ) := by
    unfold q
    push_cast
    rw [eq_div_iff nz,mul_comm,eq]
  obtain ⟨s,hs⟩ := integral_of_rational_square (n := 4*(d:ℤ)-3) rat (by push_cast;exact sq)
  rw [hs] at sq eq
  refine ⟨s,hs,Int.cast_injective (α := ℂ) ?_,Int.cast_injective (α := ℂ) ?_⟩
  · push_cast;exact sq
  push_cast;exact eq

theorem irrational_case (hd : 2 ≤ d) (n : t+u = d^2)
    (quad : a^2+a-((d:ℂ)-1) = 0) (tr : (d:ℂ)+t*a+u*(-a-1) = 0)
    (irr : ∀ q : ℚ, a ≠ (q:ℂ)) :
    t = u ∧ (d:ℂ) - (d:ℂ)^2/2 = 0 ∧ d = 2 := by
  have eq : t = u := by
    by_contra ne
    obtain ⟨s,e,_⟩ := unequal_multiplicities n quad tr ne
    apply irr (((s:ℚ)-1)/2)
    push_cast
    linear_combination e/2
  exact ⟨eq,equal_multiplicities hd n tr eq⟩

theorem integer_trace (n : t+u = d^2)
    (tr : (d:ℂ)+t*a+u*(-a-1) = 0) {s : ℤ} (e : 2*a+1 = (s:ℂ)) :
    (d:ℚ) + t*((s-1:ℚ)/2) + ((d:ℚ)^2 - t)*((-s-1:ℚ)/2) = 0 := by
  have nc : (t:ℂ)+u = (d:ℂ)^2 := by exact_mod_cast n
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [← e,← nc]
  linear_combination tr

theorem eliminate {s : ℤ} (sq : s^2 = 4*(d:ℤ)-3)
    (eq : (2*(t:ℤ)-d^2)*s = (d:ℤ)^2-2*d) :
    s^5 + s^4 + 6*s^3 - 2*s^2 + (9-32*(t:ℤ))*s = 15 := by
  linear_combination ((s+1)*(s^2+4*(d:ℤ)+3)-8)*sq - 16*eq

theorem possibilities (hd : 2 ≤ d) {s : ℤ} (sq : s^2 = 4*(d:ℤ)-3)
    (eq : s^5 + s^4 + 6*s^3 - 2*s^2 + (9-32*(t:ℤ))*s = 15) :
    d = 3 ∨ d = 7 ∨ d = 57 := by
  have dv : s ∣ 15 := ⟨s^4+s^3+6*s^2-2*s+(9-32*(t:ℤ)),by rw [← eq];ring⟩
  have div : s.natAbs ∣ 15 := Int.natAbs_dvd_natAbs.mpr dv
  have le := Nat.le_of_dvd (by decide : 0 < 15) div
  have list : ∀ i : Fin 16, i.val ∣ 15 → i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 15 := by
    decide
  rw [← Int.natAbs_sq] at sq
  have values : s.natAbs = 1 ∨ s.natAbs = 3 ∨ s.natAbs = 5 ∨ s.natAbs = 15 :=
    list ⟨s.natAbs,Nat.lt_succ_of_le le⟩ div
  rcases values with e|e|e|e <;> rw [e] at sq <;> norm_num at sq <;> omega

end HoffmanSingleton

open HoffmanSingleton
theorem UGraph.hoffman_singleton {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : UGraph V E) {d : ℕ} (h : G.Moore d 2) (hd : 2 ≤ d) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  obtain ⟨a,t,u,_,n,q,tr⟩ := G.moore_two_spectrum h (by omega)
  by_cases eq : t = u
  · exact .inl (equal_multiplicities hd n tr eq).2
  obtain ⟨s,_,sq,v⟩ := unequal_multiplicities n q tr eq
  exact .inr (possibilities hd sq (eliminate sq v))

end Xu
