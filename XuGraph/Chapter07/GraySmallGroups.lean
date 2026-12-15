import XuGraph.Chapter07.GrayWireCases

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

abbrev Phase (n : ℕ) := Multiplicative (ZMod n)
abbrev Plane := Phase 3 × Phase 3

theorem cyclic_phase (h : IsCyclic K) (c : Nat.card K = n) :
    Nonempty (Phase n ≃* K) := by
  subst n
  exact ⟨zmodCyclicMulEquiv h⟩

theorem nontop_three [Finite K] (c : Nat.card K = 9) (a : ¬IsCyclic K)
    {x : K} (j : x ≠ 1) : orderOf x = 3 := by
  obtain ⟨i,b,k⟩ := (Nat.dvd_prime_pow (m := 2) Nat.prime_three).mp
    (show orderOf x ∣ 3^2 by simpa [c] using orderOf_dvd_natCard x)
  interval_cases i
  · exact (j (orderOf_eq_one_iff.mp k)).elim
  · exact k
  exact (a (isCyclic_of_orderOf_eq_card x (k.trans c.symm))).elim

def fromPhase {x : K} (h : orderOf x = n) [NeZero n] : Phase n →* K where
  toFun a := x ^ a.toAdd.val
  map_one' := by change x ^ (0 : ZMod n).val = 1; simp
  map_mul' a b := by
    change x ^ (a.toAdd + b.toAdd).val = x ^ a.toAdd.val * x ^ b.toAdd.val
    rw [ZMod.val_add,← pow_add]
    conv => lhs; arg 2; rhs; rw [← h]
    exact pow_mod_orderOf _ _

theorem fromPhase_inj {x : K} [NeZero n] (h : orderOf x = n) {u : Phase n}
    (e : fromPhase h u = 1) : u = 1 := by
  change x ^ u.toAdd.val = 1 at e
  have t := orderOf_dvd_iff_pow_eq_one.mpr e
  rw [h] at t
  exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt t (ZMod.val_lt _)))

theorem exists_outside (a : ¬IsCyclic K) (x : K) : ∃ y, y ∉ Subgroup.zpowers x := by
  by_contra! t
  exact a ⟨x,fun y => Subgroup.mem_zpowers_iff.mp (t y)⟩

def axes {x y : K} (c : Nat.card K = 9) (i : orderOf x = 3) (j : orderOf y = 3) :
    Plane →* K where
  toFun v := fromPhase i v.1 * fromPhase j v.2
  map_one' := by simp
  map_mul' a b := by
    have f := IsPGroup.commutative_of_card_eq_prime_sq (p := 3) c
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc,mul_assoc,← mul_assoc (fromPhase i b.1),f (fromPhase i b.1) (fromPhase j a.2)]
    simp only [mul_assoc]

theorem axes_kernel {x y : K} (c : Nat.card K = 9) (i : orderOf x = 3) (j : orderOf y = 3)
    (b : y ∉ Subgroup.zpowers x) (u : Plane) (k : axes c i j u = 1) : u = 1 := by
  have f : fromPhase i u.1 * fromPhase j u.2 = 1 := k
  have z : fromPhase j u.2 ∈ Subgroup.zpowers x := by
    rw [eq_inv_of_mul_eq_one_right f]
    exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
  have r : u.2 = 1 := by
    change y ^ u.2.toAdd.val ∈ Subgroup.zpowers x at z
    have a := u.2.toAdd.val_lt
    interval_cases h : u.2.toAdd.val
    · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h)
    · rw [pow_one] at z
      contradiction
    have l := (Subgroup.zpowers x).pow_mem z 2
    rw [← pow_mul,show 2*2 = 3+1 by rfl,pow_succ,← j,pow_orderOf_eq_one,one_mul] at l
    contradiction
  rw [r,map_one,mul_one] at f
  exact Prod.ext (fromPhase_inj i f) r

theorem independent_pair [Finite K] (c : Nat.card K = 9) (a : ¬IsCyclic K) {x : K} (u : x ≠ 1) :
    ∃ e : Plane ≃* K, e (Multiplicative.ofAdd 1,1) = x := by
  obtain ⟨y,b⟩ := exists_outside a x
  have i := nontop_three c a u
  have j := nontop_three c a (x := y) (by rintro rfl;exact b (Subgroup.one_mem _))
  refine ⟨MulEquiv.ofBijective (axes c i j) ?_,?_⟩
  · apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,?_⟩
    · intro w z v
      exact inv_mul_eq_one.mp (axes_kernel c i j b (w⁻¹*z) (by rw [map_mul,map_inv,v,inv_mul_cancel]))
    · rw [Nat.card_prod,c]
      change Nat.card (ZMod 3) * Nat.card (ZMod 3) = _
      rw [Nat.card_zmod]
  change x ^ 1 * y ^ 0 = _
  simp

theorem order_nine [Finite K] (c : Nat.card K = 9) :
    Nonempty (Phase 9 ≃* K) ∨ Nonempty (Plane ≃* K) := by
  by_cases a : IsCyclic K
  · exact .inl (cyclic_phase a c)
  haveI := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card K by omega)
  obtain ⟨x,u⟩ := exists_ne (1 : K)
  obtain ⟨e,_⟩ := independent_pair c a u
  exact .inr ⟨e⟩

def Anchor (v : K) := ∀ x : K, x ≠ 1 → ∃ e : K ≃* K, e x = v

theorem plane_anchor : Anchor ((Multiplicative.ofAdd 1,1) : Plane) := by
  have c : Nat.card Plane = 9 := by
    rw [Nat.card_prod]
    change Nat.card (ZMod 3) * Nat.card (ZMod 3) = _
    rw [Nat.card_zmod]
  have a : ¬IsCyclic Plane := by
    intro k
    obtain ⟨g,l⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp k
    have b : ∀ x : Plane, x^3 = 1 := by decide +kernel
    have t := orderOf_dvd_iff_pow_eq_one.mpr (b g)
    rw [l,c] at t
    contradiction
  intro x v
  obtain ⟨e,w⟩ := independent_pair c a v
  exact ⟨e.symm,e.symm_apply_eq.mpr w.symm⟩

theorem cyclic_anchor {n : ℕ} (t : n.Prime) :
    Anchor (Multiplicative.ofAdd 1 : Phase n) := by
  haveI : NeZero n := ⟨t.ne_zero⟩
  intro x h
  have c : Nat.card (Phase n) = n := Nat.card_zmod _
  have v := (Nat.dvd_prime t).mp (show orderOf x ∣ n by simpa only [c] using orderOf_dvd_natCard x)
  have hx : orderOf x = n := v.resolve_left (fun b => h (orderOf_eq_one_iff.mp b))
  have e : Function.Bijective (fromPhase hx) := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j b => inv_mul_eq_one.mp (fromPhase_inj hx ?_),rfl⟩
    rw [map_mul,map_inv,b,inv_mul_cancel]
  haveI : Fact (1 < n) := ⟨t.one_lt⟩
  let f := MulEquiv.ofBijective (fromPhase hx) e
  refine ⟨f.symm,f.toEquiv.symm_apply_eq.mpr ?_⟩
  change x = x ^ (1 : ZMod n).val
  rw [ZMod.val_one,pow_one]

end Flags.Cubic

end
end Xu
