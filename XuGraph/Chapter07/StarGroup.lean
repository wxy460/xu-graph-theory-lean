import XuGraph.Chapter07.PermutationSum
import XuGraph.Chapter01.MeanDistance

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph
open Sum

theorem split_group [Nontrivial W] {T : UGraph (V ⊕ W) E}
    (h : ∀ z w, T.Adj z w ↔ z ≠ w ∧ (z.isLeft = true ∨ w.isLeft = true)) :
    T.pointGroup = permSum (⊤ : Subgroup (Equiv.Perm V)) (⊤ : Subgroup (Equiv.Perm W)) := by
  have ht (z : V ⊕ W) : z.isLeft = true ↔ ∀ w, z ≠ w → T.Adj z w := by
    refine ⟨fun t w d => (h z w).mpr ⟨d,.inl t⟩,?_⟩
    rintro k
    cases z with
    | inl => rfl
    | inr y =>
      obtain ⟨u,e⟩ := exists_ne y
      have t := (h _ _).mp (k (inr u) (inr_injective.ne e.symm))
      simp at t
  have l : relGroup (@Ne V) = ⊤ :=
    top_unique fun p _ x y => p.injective.ne_iff.symm
  have r : relGroup (fun (_ _ : W) => False) = ⊤ := top_unique fun _ _ _ _ => Iff.rfl
  rw [← l,← r]
  apply PermSum.group_eq True
  · intro i j; simp [h]
  · intro i j; simp [h]
  · intro i j; simp [h]
  · intro i j; simp [h]
  intro p hp z
  apply Bool.eq_iff_iff.mpr
  rw [ht,ht]
  refine ⟨fun t w d => (hp z w).mpr (t _ (p.injective.ne d)),?_⟩
  intro t w
  obtain ⟨u,rfl⟩ := p.surjective w
  exact fun d => (hp z u).mp (t u (p.injective.ne_iff.mp d))

theorem star_group (V : Type*) [Nontrivial V] :
    (starGraph V).pointGroup =
      permSum (⊤ : Subgroup (Equiv.Perm Unit)) (⊤ : Subgroup (Equiv.Perm V)) := by
  apply split_group
  rintro (⟨⟩|x) (⟨⟩|y) <;> simp [Adj,starGraph,completeBipartite]

theorem single_star :
    Nat.card (starGraph Unit).pointGroup = 2 ∧
    (starGraph Unit).pointGroup ≠
      permSum (⊤ : Subgroup (Equiv.Perm Unit)) (⊤ : Subgroup (Equiv.Perm Unit)) := by
  let G := starGraph Unit
  have g : G.pointGroup = ⊤ := by
    have t : ∀ x y, G.Adj x y ↔ x ≠ y := by
      rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩) <;> simp [G,Adj,starGraph,completeBipartite]
    exact top_unique fun p _ x y => (t x y).trans (p.injective.ne_iff.symm.trans (t _ _).symm)
  have a : Nat.card (starGraph Unit).pointGroup = 2 := by
    change Nat.card G.pointGroup = 2
    rw [g,Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm]
    rfl
  refine ⟨a,fun e => ?_⟩
  rw [e,← Nat.card_congr (permSumIso _ _).toEquiv,Nat.card_prod,
    Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm] at a
  contradiction

def fourMinus : UGraph (Fin 2 ⊕ Fin 2) (Unit ⊕ (Fin 2 × Fin 2)) where
  vertices := inferInstance
  ends
    | .inl _ => s(.inl 0,.inl 1)
    | .inr (i,j) => s(.inl i,.inr j)

theorem fourMinus_adj (x y) : fourMinus.Adj x y ↔
    x ≠ y ∧ (x.isLeft = true ∨ y.isLeft = true) := by
  rcases x with i|i <;> rcases y with j|j <;>
    simp [Adj,fourMinus,Sum.exists]
  fin_cases i <;> fin_cases j <;> decide

theorem fourMinus_group :
    fourMinus.pointGroup = permSum (⊤ : Subgroup (Equiv.Perm (Fin 2)))
      (⊤ : Subgroup (Equiv.Perm (Fin 2))) := split_group fourMinus_adj

end UGraph

end
end Xu
