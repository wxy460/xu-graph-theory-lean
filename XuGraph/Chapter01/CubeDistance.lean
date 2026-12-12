import XuGraph.Chapter01.Cube
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Algebra.BigOperators.Fin

namespace Xu
open Finset SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

private theorem mapped_edist {U Z : Type*} {A : SimpleGraph U} {B : SimpleGraph Z}
      (g : A ≃g B) (a b : U) : B.edist (g a) (g b) ≤ A.edist a b := by
    refine le_iInf fun p => ?_
    have h := (p.map g.toHom).edist_le
    rw [SimpleGraph.Walk.length_map] at h
    exact h

theorem iso_edist (f : G ≃g H) (x y : V) : H.edist (f x) (f y) = G.edist x y := by
  exact le_antisymm (mapped_edist f x y) (by simpa using mapped_edist f.symm (f x) (f y))

def bitDifferences (x y : Fin n → Bool) := #{i | x i ≠ y i}

theorem bitDifferences_zero (x y : Fin n → Bool) : bitDifferences x y = 0 ↔ x = y := by
  simp [bitDifferences,funext_iff]

theorem bitDifferences_cons (x y : Bool × (Fin n → Bool)) :
    bitDifferences (Fin.consEquiv (fun _ : Fin (n+1) => Bool) x)
      (Fin.consEquiv (fun _ : Fin (n+1) => Bool) y) =
      (if x.1 = y.1 then 0 else 1) + bitDifferences x.2 y.2 := by
  simp only [bitDifferences,card_filter,Fin.sum_univ_succ,Fin.consEquiv_apply,
    Fin.cons_zero,Fin.cons_succ,ne_eq,ite_not]

def cubeProduct (n : ℕ) : (completeGraph Bool □ cube n) ≃g cube (n+1) where
  toEquiv := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  map_rel_iff' := by
    intro x y
    let f := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    change bitDifferences (f x) (f y) = 1 ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (bitDifferences x.2 y.2 = 1 ∧ x.1 = y.1)
    rw [bitDifferences_cons,← bitDifferences_zero]
    by_cases e : x.1 = y.1 <;> simp [e]

theorem cube_product (n : ℕ) : Nonempty ((completeGraph Bool □ cube n) ≃g cube (n+1)) :=
  ⟨cubeProduct n⟩

theorem cube_one : Nonempty (completeGraph Bool ≃g cube 1) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ => b,fun x => x 0,fun _ => rfl,fun x => funext fun i =>
      congrArg x (Subsingleton.elim _ i)⟩
  refine ⟨⟨e,?_⟩⟩
  intro x y
  change bitDifferences (e x) (e y) = 1 ↔ x ≠ y
  by_cases h : x = y <;> simp [bitDifferences,e,h]

theorem cube_edist (n : ℕ) (x y : Fin n → Bool) :
    (cube n).edist x y = bitDifferences x y := by
  induction n with
  | zero =>
    have eq := Subsingleton.elim x y
    rw [edist_eq_zero_iff.mpr eq,(bitDifferences_zero x y).mpr eq,Nat.cast_zero]
  | succ n ih =>
    obtain ⟨a,rfl⟩ := (cubeProduct n).surjective x
    obtain ⟨b,rfl⟩ := (cubeProduct n).surjective y
    rw [iso_edist,edist_boxProd,ih]
    have c : bitDifferences (cubeProduct n a) (cubeProduct n b) = _ := bitDifferences_cons a b
    rw [c,Nat.cast_add]
    by_cases eq : a.1 = b.1
    · rw [if_pos eq,edist_eq_zero_iff.mpr eq,Nat.cast_zero]
    · rw [if_neg eq,edist_eq_one_iff_adj.mpr (show (completeGraph Bool).Adj a.1 b.1 from eq),
        Nat.cast_one]

theorem cube_diameter (n : ℕ) : (cube n).ediam = n := by
  refine le_antisymm (ediam_le_iff.mpr ?_) ?_
  · intro x y
    rw [cube_edist,ENat.coe_le_coe]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · have h := edist_le_ediam (G := cube n) (u := fun _ => false) (v := fun _ => true)
    simpa [cube_edist,bitDifferences] using h

end Xu
