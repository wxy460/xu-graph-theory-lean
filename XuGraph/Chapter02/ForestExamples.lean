import XuGraph.Chapter02.ForestSize

namespace Xu
open Finset
namespace UGraph
variable {V E : Type*} (G : UGraph V E)

theorem components_pos [Fintype V] : 0 < G.components := by
  letI := G.vertices.map (Quotient.mk G.related)
  exact Nat.card_pos

theorem forest_leaves [Fintype V] [Fintype E] [DecidableEq V] (h : G.Forest)
    (pos : ∀ x, ¬G.Isolated x) : 2 * G.components ≤ #{x | G.degree x = 1} := by
  have le : ∑ _x : V, 2 ≤ (∑ x, G.degree x) + ∑ x, if G.degree x = 1 then 1 else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have p : G.degree x ≠ 0 := pos x
    split <;> omega
  rw [sum_const,card_univ,smul_eq_mul,G.handshaking,← sum_filter,sum_const,smul_eq_mul,mul_one] at le
  have eq := G.forest_size.mp h
  unfold order at eq
  omega

end UGraph

namespace Bondy
variable {X I : Type*} (A : I → Set X)

def erase (x : X) (i : I) := A i \ {x}

theorem agree_off {x : X} {i j : I} (eq : erase A x i = erase A x j)
    {y : X} (ne : y ≠ x) : y ∈ A i ↔ y ∈ A j := by
  have e := Set.ext_iff.mp eq y
  simpa [erase,ne] using e

theorem disagree (inj : Function.Injective A) {x : X} {i j : I}
    (ne : i ≠ j) (eq : erase A x i = erase A x j) : ¬ (x ∈ A i ↔ x ∈ A j) := by
  intro h
  apply ne
  apply inj
  ext y
  by_cases e : y = x
  · rwa [e]
  exact agree_off A eq e

theorem erase_injective [Fintype X] [Fintype I] [Nonempty X] (inj : Function.Injective A)
    (le : Fintype.card I ≤ Fintype.card X) : ∃ x, Function.Injective (erase A x) := by
  classical
  by_contra! bad
  unfold Function.Injective at bad
  push Not at bad
  choose i j eq ne using bad
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let G : UGraph I X := ⟨⟨i x₀⟩,fun x => s(i x,j x)⟩
  have h : G.Forest := by
    apply G.forest_iff_essential.mpr
    intro x
    refine ⟨{k | x ∈ A k},Set.ext fun y => ?_⟩
    rw [G.sides (e := y) (x := i y) (y := j y) rfl,Set.mem_singleton_iff]
    simp only [Set.mem_setOf_eq]
    by_cases e : y = x
    · subst y
      exact iff_of_true (disagree A inj (ne x) (eq x)) rfl
    exact iff_of_false (fun h => h (agree_off A (eq y) (Ne.symm e))) e
  have pos := G.components_pos
  have count : Fintype.card X + G.components = Fintype.card I := G.forest_size.mp h
  omega

def sharpFamily (X : Type*) : Option X → Set X
  | none => ∅
  | some x => {x}

theorem sharp (X : Type*) : Function.Injective (sharpFamily X) ∧
    ∀ x, ¬Function.Injective (erase (sharpFamily X) x) := by
  constructor
  · rintro (_|a) (_|b) <;> simp [sharpFamily]
  intro x h
  exact Option.some_ne_none x (h (show erase (sharpFamily X) x (some x) =
    erase (sharpFamily X) x none by simp [erase,sharpFamily]))

end Bondy
end Xu
