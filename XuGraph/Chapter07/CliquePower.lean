import XuGraph.Chapter07.CliqueAffine
import XuGraph.Chapter07.SharpPrime
import Mathlib.FieldTheory.Finite.GaloisField

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

def replace (e : V ≃ W) : Dart V ≃ Dart W where
  toFun p := ⟨e p.base,e p.tip,e.injective.ne p.ne⟩
  invFun p := ⟨e.symm p.base,e.symm p.tip,e.symm.injective.ne p.ne⟩
  left_inv _ := Dart.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv _ := Dart.ext (e.apply_symm_apply _) (e.apply_symm_apply _)

theorem preserve (e : V ≃ W) (p q : Dart V) :
    joined p q ↔ joined (replace e p) (replace e q) := by
  change joined p q ↔
    (e p.base = e q.base ∧ replace e p ≠ replace e q) ∨ replace e (turn p) = replace e q
  rw [joined,e.apply_eq_iff_eq,(replace e).injective.ne_iff,(replace e).apply_eq_iff_eq]

theorem sufficient [Fintype V] (h : IsPrimePow (Fintype.card V)) : HasModel (joined (V := V)) := by
  obtain ⟨p,r,hp,hr,k⟩ := (isPrimePow_nat_iff _).mp h
  letI := Fact.mk hp
  have eq : Nat.card V = Nat.card (GaloisField p r) := by
    rw [Nat.card_eq_fintype_card,GaloisField.card _ _ hr.ne',k]
  obtain ⟨e⟩ := Finite.card_eq.mp eq
  exact ⟨_,_,⟨(Coordinates.model _).relabel (replace e) (preserve e)⟩⟩

theorem problem747d [Fintype V] (P : Ports G W) (c : G.Complete) (d : H.Complete) :
    HasModel (graph P H).Adj ↔ IsPrimePow G.order := by
  rw [equivalent P c d]
  obtain ⟨x⟩ := G.vertices
  obtain ⟨i⟩ := H.vertices
  have t := external P c.1.1 (x,i)
  exact ⟨Sharp.necessary (Fintype.one_lt_card_iff.mpr ⟨_,_,t⟩),sufficient⟩

abbrev Choice (n : ℕ) := Ports (clique (Fin (n+1))) (Fin n)

theorem choose_ports (n : ℕ) : Nonempty (Choice n) := by
  apply ports_iff.mpr
  intro i
  rw [UGraph.complete_degree _ (is_clique _)]
  simp [UGraph.order]

theorem iff_power [NeZero n] (P : Choice n) :
    HasModel (graph P (clique (Fin n))).Adj ↔ IsPrimePow (n+1) := by
  rw [problem747d P (is_clique _) (is_clique _)]
  simp [UGraph.order]

theorem six_fails : ¬IsPrimePow 6 := by
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  decide +kernel

theorem counterexample :
    Nonempty (Choice 5) ∧ ∀ P : Choice 5, ¬HasModel (graph P (clique (Fin 5))).Adj :=
  ⟨choose_ports _,fun P h => six_fails ((iff_power P).mp h)⟩

theorem first_failure {n : ℕ} [NeZero n] (h : n < 5) (P : Choice n) :
    HasModel (graph P (clique (Fin n))).Adj := by
  rw [iff_power,isPrimePow_iff_card_primeFactors_eq_one]
  have := NeZero.pos n
  interval_cases n <;> decide +kernel

end Double

end Replacement

end
end Xu
