import XuGraph.Chapter07.GrayPaired

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

variable [Finite V] [Finite W]

def regularMap (i : FreeOn p) (s : Nat.card K = Nat.card V) (x : V) : K ≃ V :=
  Equiv.ofBijective (fun g => p g x) ((Nat.bijective_iff_injective_and_card _).mpr ⟨i x,s⟩)

theorem Paired.regular_dual (d : Paired R p q) (i : FreeOn p) (j : FreeOn q)
    (s : Nat.card K = Nat.card V) (t : Nat.card K = Nat.card W)
    (x : V) (a : W) (σ : K ≃* K)
    (f : ∀ k, R x (q k a) ↔ R x (q (σ k)⁻¹ a)) : Dual R := by
  let l := regularMap i s x
  let r := regularMap j t a
  refine ⟨l.symm.trans (σ.toEquiv.trans r),r.symm.trans (σ.toEquiv.trans l),?_⟩
  intro y b
  obtain ⟨g,rfl⟩ := l.surjective y
  obtain ⟨k,rfl⟩ := r.surjective b
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  change R (p g x) (q k a) ↔ R (p (σ k) x) (q (σ g) a)
  rw [d.shift,d.shift,f (g⁻¹ * k),map_mul,map_inv σ,mul_inv_rev,inv_inv]

omit [Finite V] [Finite W] in
theorem Board.occurs (h : Board R) : ∃ x y, R x y := by
  by_contra! t
  have i : IsEmpty V := ⟨fun x => by
    obtain ⟨y,a⟩ := h.exists_right x
    exact t x y a⟩
  have j : IsEmpty W := ⟨fun y => by
    obtain ⟨x,a⟩ := h.exists_left y
    exact t x y a⟩
  exact h.no ⟨Equiv.equivOfIsEmpty _ _,Equiv.equivOfIsEmpty _ _,fun x => isEmptyElim x⟩

theorem Board.pick (h : Board R) (hp : Nat.Prime m) (s : m ^ n ∣ Nat.card V * 3) :
    ∃ U : Subgroup (motion R), Nat.card U = m ^ n := by
  obtain ⟨x,_,_⟩ := h.occurs
  haveI : Nonempty V := ⟨x⟩
  haveI : Fact m.Prime := ⟨hp⟩
  exact Sylow.exists_subgroup_card_pow_prime m (s.trans h.divides)

omit [Finite W] in
theorem Board.small (h : Board R) : 3 ≤ Nat.card V := by
  obtain ⟨_,y,_⟩ := h.occurs
  rw [← h.right y]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

theorem Board.not_abelian {A : Type} [CommGroup A] {u : A →* Equiv.Perm V}
    {v : A →* Equiv.Perm W} (h : Board R) (d : Paired R u v) (s : Nat.card A = Nat.card V)
    (o : Odd (Nat.card A)) (w : Nat.Coprime (Nat.card A) 3) : False := by
  obtain ⟨x,y,_⟩ := h.occurs
  exact h.no (d.regular_dual (d.free h o w) (d.turn.free h.turn o w) s
    (s.trans h.equal) x y (MulEquiv.inv A) (fun k => by simp))

theorem Board.not_prime (h : Board R) (hp : Nat.Prime m) (b : 3 < m)
    (s : Nat.card V = m) : False := by
  haveI : Fact m.Prime := ⟨hp⟩
  obtain ⟨U,c⟩ := h.pick (n := 1) hp (by rw [s,pow_one];exact dvd_mul_right _ _)
  rw [pow_one] at c
  haveI := isCyclic_of_prime_card c
  letI := IsCyclic.commGroup (α := U)
  exact h.not_abelian ((paired R).sub U) (c.trans s.symm) (by rw [c];exact hp.odd_of_ne_two (by omega))
    (by rw [c];exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) b))

theorem Board.not_square (h : Board R) (hp : Nat.Prime m) (b : 3 < m)
    (s : Nat.card V = m^2) : False := by
  haveI : Fact m.Prime := ⟨hp⟩
  obtain ⟨U,c⟩ := h.pick (n := 2) hp (by rw [s];exact dvd_mul_right _ _)
  letI := IsPGroup.commGroupOfCardEqPrimeSq c
  exact h.not_abelian ((paired R).sub U) (c.trans s.symm)
    (by rw [c];exact (hp.odd_of_ne_two (by omega)).pow)
    (by rw [c];exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) b)).pow_left _)

end Flags.Cubic

end
end Xu
