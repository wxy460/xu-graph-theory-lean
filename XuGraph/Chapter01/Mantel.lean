import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import XuGraph.Chapter01.Parts
import Mathlib.Tactic.IntervalCases

namespace Xu
open Finset SimpleGraph

theorem square_mod_four (n : ℕ) : n^2 % 4 = n % 2 := by
  rw [pow_two, Nat.mul_mod]
  have lt := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases h : n % 4 <;> norm_num <;> omega

theorem two_part_turan (n : ℕ) : #(turanGraph n 2).edgeFinset = n^2 / 4 := by
  rw [card_edgeFinset_turanGraph]
  have a := square_mod_four n
  have lt := Nat.mod_lt n (by decide : 0 < 2)
  interval_cases h : n % 2 <;> norm_num [Nat.choose_two_right]
  omega

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mantel (h : G.CliqueFree 3) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 ∧
    (#G.edgeFinset = Fintype.card V ^ 2 / 4 ↔ Nonempty (G ≃g turanGraph (Fintype.card V) 2)) := by
  have e := turan_extremal G (k := 2) (by decide) h
  rw [two_part_turan] at e
  exact e

theorem mantel_equality (h : G.CliqueFree 3) :
    4 * #G.edgeFinset ≤ Fintype.card V ^ 2 ∧
    (4 * #G.edgeFinset = Fintype.card V ^ 2 ↔
    Fintype.card V % 2 = 0 ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 2)) := by
  obtain ⟨a,b⟩ := mantel G h
  rw [← b]
  have := square_mod_four (Fintype.card V)
  omega

theorem complement_count [DecidableRel Gᶜ.Adj] :
    2 * (#G.edgeFinset + #Gᶜ.edgeFinset) = Fintype.card V * (Fintype.card V - 1) := by
  have pair (x : V) : G.degree x + Gᶜ.degree x = Fintype.card V - 1 := by
    rw [degree_compl]
    have := G.degree_lt_card_verts x
    omega
  rw [mul_add, ← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges,
    ← sum_add_distrib, sum_congr rfl (fun x _ => pair x), sum_const, smul_eq_mul, card_univ]

omit [Fintype V] [DecidableRel G.Adj] in
theorem every_three :
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) ↔
    Gᶜ.CliqueFree 3 := by
  rw [cliqueFree_iff]
  constructor
  · intro h
    constructor
    intro f
    have e (i j : Fin 3) (hij : i ≠ j) : f i ≠ f j ∧ ¬ G.Adj (f i) (f j) :=
      (G.compl_adj _ _).mp (f.map_adj_iff.mpr hij)
    have a := e 0 1 (by decide)
    have b := e 0 2 (by decide)
    have c := e 1 2 (by decide)
    exact (h _ _ _ a.1 b.1 c.1).elim a.2 (fun r => r.elim b.2 c.2)
  · intro h x y z xy xz yz
    by_contra! bad
    let f : Fin 3 → V := ![x,y,z]
    have edges : ∀ i j, i ≠ j → Gᶜ.Adj (f i) (f j) := by
      have a : Gᶜ.Adj x y := ⟨xy, bad.1⟩
      have b : Gᶜ.Adj x z := ⟨xz, bad.2.1⟩
      have c : Gᶜ.Adj y z := ⟨yz, bad.2.2⟩
      intro i j
      fin_cases i <;> fin_cases j <;> intro ne <;>
        first | exact (ne rfl).elim | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm
    have inj : Function.Injective f := fun i j eq => by_contra fun ne => (edges i j ne).ne eq
    exact h.false ⟨⟨f,inj⟩, fun {i j} => ⟨fun a => fun e => a.ne (congrArg f e), edges i j⟩⟩

def sparseBound (n : ℕ) := if n % 2 = 0 then (n/2)^2 - n/2 else (n/2)^2

theorem sparse_arithmetic {n a b : ℕ} (count : 2 * (a+b) = n*(n-1)) :
    (b ≤ n^2 / 4 ↔ sparseBound n ≤ a) ∧ (b = n^2 / 4 ↔ sparseBound n = a) := by
  have h : n * (n-1) + n = n^2 := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (by nlinarith [Nat.le_mul_self n])]
    ring
  have d : n^2 / 4 = (n/2)^2 + (n%2)*(n/2) := by
    have eq := Nat.div_add_mod n 2
    have lt := Nat.mod_lt n (by decide : 0 < 2)
    interval_cases hn : n % 2
    · have sq : n ^ 2 = 4 * (n/2)^2 := by
        conv_lhs => rw [← eq]
        ring
      omega
    · have sq : n ^ 2 = 4 * (n/2)^2 + 4 * (n/2) + 1 := by
        conv_lhs => rw [← eq]
        ring
      omega
  have lt := Nat.mod_lt n (by decide : 0 < 2)
  unfold sparseBound
  have h4 := square_mod_four n
  have hq := Nat.div_add_mod (n^2) 4
  have ge : n/2 ≤ (n/2)^2 := by rw [sq]; exact Nat.le_mul_self _
  interval_cases hn : n % 2 <;> simp at d ⊢ <;> omega

theorem sparse_lower (h : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) : sparseBound (Fintype.card V) ≤ #G.edgeFinset := by
  classical
  exact (sparse_arithmetic (complement_count G)).1.mp (mantel Gᶜ ((every_three G).mp h)).1

theorem sparse_sharp (n : ℕ) :
    let H := (turanGraph n 2)ᶜ
    Hᶜ.CliqueFree 3 ∧ #H.edgeFinset = sparseBound n := by
  intro H
  have eq : Hᶜ = turanGraph n 2 := compl_compl _
  refine ⟨eq.symm ▸ turanGraph_cliqueFree (r := 2) (by decide), ?_⟩
  have cnt := complement_count (turanGraph n 2)
  rw [Fintype.card_fin, add_comm] at cnt
  exact ((sparse_arithmetic cnt).2.mp (two_part_turan n)).symm

end Xu
