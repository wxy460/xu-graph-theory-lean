import XuGraph.Chapter01.Degrees
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation

namespace Xu

def exampleD : DGraph (Fin 5) (Fin 9) :=
  ⟨inferInstance, ![(0, 1), (2, 1), (2, 2), (3, 2), (1, 3), (1, 3), (4, 1), (1, 4), (2, 4)]⟩

def exampleH : DGraph (ULift (Fin 5)) (ULift (Fin 9)) :=
  ⟨inferInstance, fun a => (exampleD.ends a.down).map ULift.up ULift.up⟩

def exampleIso : exampleD.Iso exampleH where
  vertex := Equiv.ulift.symm
  edge := Equiv.ulift.symm
  map_ends _ := rfl

theorem exampleD_features :
    exampleD.Loop 2 ∧ exampleD.Parallel 4 5 ∧ exampleD.Opposite 6 7 :=
  ⟨rfl, ⟨by decide, rfl⟩, by decide, rfl⟩

def petersen : UGraph (Bool × Fin 5) (Fin 3 × Fin 5) :=
  ⟨inferInstance, fun ⟨t, i⟩ =>
    if t = 0 then s((false, i), (false, i + 1))
    else if t = 1 then s((true, i), (true, i + 2))
    else s((false, i), (true, i))⟩

theorem petersen_counts : petersen.order = 10 ∧ petersen.size = 15 := by
  simp [UGraph.order, UGraph.size]

abbrev KSets (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def johnson (n k i : ℕ) : SimpleGraph (KSets n k) where
  Adj x y := x ≠ y ∧ (x.val ∩ y.val).card = i
  symm := by
    intro x y h
    exact ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def kneser (n k : ℕ) := johnson n k 0

theorem johnson_order (n k : ℕ) : Fintype.card (KSets n k) = n.choose k := by
  simp [KSets, Fintype.card_finset_len]

def monochrome {V : Type*} (c : V → V → Bool) : Prop :=
  ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x z = c y z

private theorem five_bools (a b c d e : Bool) :
    (a = b ∧ a = c) ∨ (a = b ∧ a = d) ∨ (a = b ∧ a = e) ∨
    (a = c ∧ a = d) ∨ (a = c ∧ a = e) ∨ (a = d ∧ a = e) ∨
    (b = c ∧ b = d) ∨ (b = c ∧ b = e) ∨ (b = d ∧ b = e) ∨ (c = d ∧ c = e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem triangle (c : Fin 6 → Fin 6 → Bool) (x y z : Fin 6)
    (h : c 0 x = c 0 y ∧ c 0 x = c 0 z)
    (ne : 0 ≠ x ∧ 0 ≠ y ∧ 0 ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    monochrome c := by
  obtain ⟨a, b, d, e, f, g⟩ := ne
  by_cases hxy : c 0 x = c x y
  · exact ⟨0, x, y, a, b, e, h.1, h.1.symm.trans hxy⟩
  by_cases hxz : c 0 x = c x z
  · exact ⟨0, x, z, a, d, f, h.2, h.2.symm.trans hxz⟩
  by_cases hyz : c 0 x = c y z
  · exact ⟨0, y, z, b, d, g, h.1.symm.trans h.2, h.2.symm.trans hyz⟩
  have same {i j k : Bool} (u : i ≠ j) (v : i ≠ k) : j = k := by
    cases i <;> cases j <;> cases k <;> simp_all
  exact ⟨x, y, z, e, f, g, same hxy hxz, same hxz hyz⟩

theorem six_people (c : Fin 6 → Fin 6 → Bool) (symm : ∀ i j, c i j = c j i) :
    monochrome c := by
  have aux := five_bools (c 0 1) (c 0 2) (c 0 3) (c 0 4) (c 5 0)
  rw [symm 5 0] at aux
  rcases aux with h | h | h | h | h | h | h | h | h | h <;>
    exact triangle c _ _ _ h (by decide)

end Xu
