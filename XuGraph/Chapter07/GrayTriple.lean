import XuGraph.Chapter07.GrayLargeOdd

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

open Subgroup

theorem central_step [Finite K] (s : Nat.card K = 27) (a b : K) :
    ∃ c, c ∈ center K ∧ c ^ 3 = 1 ∧ b*a = c*(a*b) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k,r,t⟩ := IsPGroup.card_center_eq_prime_pow
    (p := 3) (n := 3) (show Nat.card K = 3^3 from s) (by decide)
  have m : 3 ∣ Nat.card (center K) := t ▸ dvd_pow_self _ r.ne'
  obtain ⟨U,w⟩ := Sylow.exists_subgroup_card_pow_prime (n := 1) 3 (by simpa using m)
  let N := U.map (center K).subtype
  have h : N ≤ center K := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  haveI : N.Normal := by
    constructor
    intro z i g
    rw [mem_center_iff.mp (h i) g,mul_inv_cancel_right]
    exact i
  have n : Nat.card N = 3 := by
    unfold N
    rw [Subgroup.card_map_of_injective
      (center K).subtype_injective,w,pow_one]
  have l := N.card_mul_index
  rw [n,index_eq_card,s] at l
  have u := IsPGroup.commutative_of_card_eq_prime_sq (p := 3)
    (show Nat.card (K ⧸ N) = 3^2 by omega)
  have e : b*a*(a*b)⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_mul,QuotientGroup.mk_inv,
      QuotientGroup.mk_mul,QuotientGroup.mk_mul,u (b : K ⧸ N) (a : K ⧸ N),mul_inv_cancel]
  refine ⟨_,h e,?_,by rw [inv_mul_cancel_right]⟩
  have z := every_pow (⟨_,e⟩ : N)
  rw [n] at z
  exact congrArg Subtype.val z

theorem central_power {a b c : K} (w : c ∈ center K) (e : b*a = c*(a*b)) (n : ℕ) :
    b^n*a = c^n*(a*b^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,e,← mul_assoc,mem_center_iff.mp w, mul_assoc,← mul_assoc (b^n),ih,
      pow_succ' c]
    simp only [mul_assoc]

theorem central_pair {a b c : K} (w : c ∈ center K) (e : b*a = c*(a*b)) (m n : ℕ) :
    b^m*a^n = c^(m*n)*(a^n*b^m) := by
  have u : c^m ∈ center K := (center K).pow_mem w m
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,ih,mul_assoc,mul_assoc,central_power w e,
      ← mul_assoc (a^n),mem_center_iff.mp u, mul_assoc,← mul_assoc (c^(m*n)),Nat.mul_succ,pow_add,
      ← mul_assoc (a^n)]

theorem reduce_cube {c : K} (e : c ^ 3 = 1) (m : ℕ) :
    ∃ i : Fin 3, c ^ i.val = c ^ m := by
  refine ⟨⟨m % 3,Nat.mod_lt _ (by decide)⟩,?_⟩
  change c ^ (m % 3) = c ^ m
  conv => rhs;rw [← Nat.mod_add_div m 3,pow_add,pow_mul,e,one_pow,mul_one]

theorem inverse_cube {c : K} (e : c ^ 3 = 1) (m : ℕ) :
    ∃ i : Fin 3, c ^ i.val = (c ^ m)⁻¹ := by
  obtain ⟨i,k⟩ := reduce_cube e (2*m)
  refine ⟨i,k.trans ?_⟩
  rw [← mul_eq_one_iff_eq_inv,← pow_add,show 2*m+m=3*m by omega,pow_mul,e,one_pow]

end Flags.Cubic

end
end Xu
