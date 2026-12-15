import XuGraph.Chapter07.GrayRotation

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Subgroup
variable {K : Type} [Group K] {a₁ a₂ c : K}

theorem Spins.inversion [Finite K] (w : Spins a₁ a₂) (s : Nat.card K ∣ 16) :
    ∃ σ : MulAut K, σ a₁ = a₁⁻¹ ∧ σ a₂ = a₂⁻¹ := by
  by_cases n : a₁*a₂ = a₂*a₁
  · let σ : MulAut K := {
      toEquiv := Equiv.inv _
      map_mul' x y := (mul_inv_rev x y).trans (w.comm n _ _)
    }
    exact ⟨σ,rfl,rfl⟩
  obtain ⟨c,j,m,i,t,z⟩ := w.same s n
  refine ⟨MulAut.conj (a₁*a₂),?_,?_⟩
  · rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,inv_mul_cancel_left,z,mul_assoc,mul_assoc,← pow_two,i,
      mem_center_iff.mp j a₂,← mul_assoc,m,one_mul]
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  calc
    a₁*a₂*a₂ = c*a₁ := by rw [mul_assoc,← pow_two,t,mem_center_iff.mp j]
    _ = a₂⁻¹*(a₁*a₂) := by rw [z,← mul_assoc,mem_center_iff.mp j,mul_assoc,inv_mul_cancel_left]

theorem Board.no_power [Finite V] [Finite W] (h : Board R) (s : Nat.card V = 2^n)
    (b : n ≤ 4) : False := by
  obtain ⟨U,r,t,l⟩ := h.core s
  have f := h.active.normal_free h t r
  have i := h.active.turn.normal_free h.turn t r
  have u := h.active.normal_size h t r l
  obtain ⟨x,a,j⟩ := h.occurs
  obtain ⟨g,v,k,m⟩ := h.active.spins h t r u j
  obtain ⟨σ,w,y⟩ := m.inversion (by rw [u,s];exact pow_dvd_pow _ b)
  exact h.no (k.dual ((paired R).sub U) h f i u w y)

theorem Board.five [Finite V] [Finite W] (h : Board R) (s : Nat.card V < 27) :
    Nat.card V ∈ ({12,15,20,21,24} : Finset ℕ) := by
  have r := h.eight s
  have i : Nat.card V ≠ 4 := fun e => h.no_power (n := 2) e (by decide)
  have j : Nat.card V ≠ 8 := fun e => h.no_power (n := 3) e (by decide)
  have k : Nat.card V ≠ 16 := fun e => h.no_power (n := 4) e (by decide)
  simp only [Finset.mem_insert,Finset.mem_singleton] at r ⊢
  omega

theorem component_five [Fintype V] [Fintype E] [DecidableEq V]
    (s : G.Simple) (r : G.Regular 3) (t : G.Semisymmetric) (x : V) (b : G.order < 54) :
    Nat.card (Part G.Adj x) ∈ ({24,30,40,42,48} : Finset ℕ) := by
  have h := of_semisymmetric s r t
  have f : Nat.card (Part G.Adj x) ≤ Nat.card V :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have j := h.parts x
  rw [Nat.card_eq_fintype_card (α := V)] at f
  unfold UGraph.order at b
  have k := (h.board x).five (by omega)
  simp only [Finset.mem_insert,Finset.mem_singleton] at k ⊢
  omega

end Flags.Cubic

end
end Xu
