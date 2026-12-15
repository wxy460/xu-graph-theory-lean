import XuGraph.Chapter07.GrayRegular

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

variable {I : Type}

def rowMap (p : K →* Equiv.Perm V) (v : I → V) (u : I × K) := p u.2 (v u.1)

def Chart (p : K →* Equiv.Perm V) (v : I → V) := Function.Bijective (rowMap p v)

def Chart.equiv {v : I → V} (a : Chart p v) : I × K ≃ V := Equiv.ofBijective _ a

theorem Chart.relabel {v : I → V} (a : Chart p v) (e : A ≃ I) :
    Chart p (v ∘ e) := (a.equiv.trans (Equiv.refl _)).bijective.comp
      (Equiv.prodCongr e (Equiv.refl K)).bijective

theorem FreeOn.rows [Finite K] (i : FreeOn p) (s : n * Nat.card K ≤ Nat.card V) :
    ∃ v : Fin n → V, Function.Injective (rowMap p v) := by
  induction n with
  | zero => exact ⟨Fin.elim0,Function.injective_of_subsingleton _⟩
  | succ n ih =>
    rw [Nat.succ_mul] at s
    obtain ⟨v,h⟩ := ih (by omega)
    have e : ¬Function.Surjective (rowMap p v) := by
      intro r
      have t := Nat.card_le_card_of_surjective _ r
      rw [Nat.card_prod,Nat.card_fin] at t
      have := Nat.card_pos (α := K)
      omega
    obtain ⟨x,r⟩ : ∃ x, ∀ u, rowMap p v u ≠ x := by simpa [Function.Surjective] using e
    have w (g k : K) (j : Fin n) (u : p g x = p k (v j)) : False := by
      apply r (j,g⁻¹*k)
      simp [rowMap,map_mul,← u]
    let y : Fin (n+1) → V := Fin.cases x v
    refine ⟨y,?_⟩
    rintro ⟨j,g⟩ ⟨l,k⟩ a
    cases j using Fin.cases <;> cases l using Fin.cases <;> simp only [rowMap,y,Fin.cases_zero,
      Fin.cases_succ] at a
    · exact Prod.ext rfl (i x a)
    · exact (w g k _ a).elim
    · exact (w k g _ a.symm).elim
    rename_i j l
    have u := @h (j,g) (l,k) a
    exact Prod.ext (congrArg (fun b => b.1.succ) u) (Prod.mk.inj u).2

theorem FreeOn.chart [Finite K] [Finite V] (i : FreeOn p) (s : Nat.card V = n * Nat.card K) :
    ∃ v : Fin n → V, Chart p v := by
  obtain ⟨v,k⟩ := i.rows s.ge
  refine ⟨v,(Nat.bijective_iff_injective_and_card _).mpr ⟨k,?_⟩⟩
  rw [Nat.card_prod,Nat.card_fin,s]

def weight (R : V → W → Prop) (q : K →* Equiv.Perm W) (x : V) (y : W) :=
  Nat.card {k // R x (q k y)}

theorem Paired.symm_weight (d : Paired R p q) (x : V) (a : W) :
    weight R q x a = weight (flip R) p a x := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.inv K) (fun k => ?_)
  change R x (q k a) ↔ R (p k⁻¹ x) a
  simpa using d.act k⁻¹ x (q k a)

theorem Board.total [Finite K] [Fintype I] (h : Board R) (x : V)
    {y : I → W} (b : Chart q y) : ∑ j, weight R q x (y j) = 3 := by
  let e := (Equiv.subtypeProdEquivSigmaSubtype (fun j k => R x (q k (y j)))).symm.trans
    (Equiv.subtypeEquivOfSubtype (p := R x) b.equiv)
  rw [← h.left x,← Nat.card_congr e,Nat.card_sigma]
  rfl

end Flags.Cubic

end
end Xu
