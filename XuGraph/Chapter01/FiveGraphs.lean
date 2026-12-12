import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Basic

namespace Xu.Five
variable {V : Type*}

def edges (vertices : List V) (adj : V → V → Bool) : List (V × V) :=
  vertices.flatMap fun x => (vertices.filter (adj x)).map (x, ·)

theorem mem_edges (vertices : List V) (adj : V → V → Bool) (x y : V) :
    (x, y) ∈ edges vertices adj ↔ x ∈ vertices ∧ y ∈ vertices ∧ adj x y := by
  simp [edges]

abbrev Word (n : ℕ) := Fin n × Fin n × Fin n

def words (n : ℕ) : List (Word n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).map (fun c => (a, b, c))

theorem all_words {n : ℕ} (x : Word n) : x ∈ words n := by
  obtain ⟨a, b, c⟩ := x
  simp [words]

def shift {n : ℕ} (x y : Word n) : Bool := x.2.1 == y.1 && x.2.2 == y.2.1

def B := edges (words 2) shift

def alphabetK := (words 3).filter fun x => x.1 != x.2.1 && x.2.1 != x.2.2

def K := edges alphabetK shift

def bitDelta (x y : Fin 2) : ℕ := if x = y then 0 else 1

def Q := edges (words 2) fun x y =>
  bitDelta x.1 y.1 + bitDelta x.2.1 y.2.1 + bitDelta x.2.2 y.2.2 == 1

def D := edges (List.finRange 8) fun i j => j == i + 1 || j == i + 2

def G := edges (List.finRange 8) fun i j =>
  let d := i.val - j.val + (j.val - i.val)
  d % 8 == 1 || d % 8 == 4

theorem B_iff (x y : Word 2) :
    (x, y) ∈ B ↔ ∃ a, y = (x.2.1, x.2.2, a) := by
  rcases y with ⟨i, j, k⟩
  simp [B, mem_edges, all_words, shift]
  exact and_congr eq_comm eq_comm

theorem K_iff (x : Word 3) (hx : x ∈ alphabetK) (y : Word 3) :
    (x, y) ∈ K ↔ ∃ a, a ≠ x.2.2 ∧ y = (x.2.1, x.2.2, a) := by
  have h : x.2.1 ≠ x.2.2 := by
    simp [alphabetK, all_words] at hx
    exact hx.2
  rw [K, mem_edges, and_iff_right hx]
  constructor
  · rintro ⟨hy, hs⟩
    simp [alphabetK, all_words] at hy
    simp [shift] at hs
    exact ⟨y.2.2, by rw [hs.2]; exact Ne.symm hy.2, Prod.ext hs.1.symm (Prod.ext hs.2.symm rfl)⟩
  · rintro ⟨a, ha, rfl⟩
    simp [alphabetK, all_words, h, Ne.symm ha, shift]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem lengths :
    B.length = 16 ∧ alphabetK.length = 12 ∧ K.length = 24 ∧ Q.length = 24 ∧
    D.length = 16 ∧ G.length = 22 := by decide +kernel

end Xu.Five
