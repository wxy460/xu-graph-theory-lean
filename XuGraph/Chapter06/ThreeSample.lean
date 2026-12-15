import XuGraph.Chapter06.ThreeBoundary
import XuGraph.Chapter04.IndexedCuts
import XuGraph.Chapter04.StrongOrientation

namespace Xu
open Finset
noncomputable section
namespace ThreeSample

def size (k : Bool) (i : Fin 3) : ℕ :=
  if k then (if i = 2 then 4 else 3) else (if i = 2 then 5 else 2)

abbrev Edge (k : Bool) := Σ i : Fin 3, Fin (size k i)

def graph (k : Bool) : DGraph (Fin 3) (Edge k) := ⟨inferInstance,fun e => (e.1,e.1+1)⟩

def lower (k : Bool) : ℕ := if k then 6 else 4

theorem cuts : ∀ k : Bool, ∀ A : Finset (Fin 3), A ≠ ∅ → A ≠ univ →
    (graph k).acrossCount A = lower k ∨ (graph k).acrossCount A = 7 := by
  decide +kernel

theorem degrees : ∀ k : Bool, ∀ i : Fin 3,
    (graph k).acrossCount {i} = if i = 1 then lower k else 7 := by decide +kernel

theorem connectivity (k : Bool) : (graph k).underlying.edgeConnectivity = lower k := by
  apply le_antisymm
  · have e := (graph k).underlying.edge_le (S := ↑({1} : Finset (Fin 3)))
      ⟨1,by simp⟩ ⟨0,by simp⟩
    rwa [(graph k).across_fin,degrees,if_pos rfl] at e
  apply (graph k).underlying.k_edge_iff.mpr
  intro S m n
  classical
  let A := S.toFinset
  have t : ↑A = S := Set.coe_toFinset S
  have a : A ≠ ∅ := fun r => m.ne_empty (by rw [← t,r,coe_empty])
  have b : A ≠ univ := fun r => n.ne_empty (by rw [← t,r,coe_univ,Set.compl_univ])
  rw [← t,(graph k).across_fin]
  rcases cuts k A a b with h|h
  · exact h.ge
  rw [h]
  cases k <;> decide

structure Row where
  ab : ℕ
  bc : ℕ
  ca : ℕ
  deriving DecidableEq, Repr

def rows (k : Bool) : List Row := (List.range (size k 0 + 1)).flatMap fun i =>
  (List.range (size k 1 + 1)).flatMap fun j =>
  (List.range (size k 2 + 1)).map fun l => ⟨i,j,l⟩

def Row.val (r : Row) (i : Fin 3) : ℕ := if i = 0 then r.ab else if i = 1 then r.bc else r.ca

def raw (n m : ℕ) : ℤ := 2*(m : ℤ) - n

def unit (m j : ℕ) : ℤ := if j < m then 1 else -1

def fixed (n m j : ℕ) : ℤ :=
  let d := (raw n m + 1) / 3
  if j < m then (if (j : ℤ) < d then -2 else 1) else
    if (j : ℤ) < (m : ℤ) - d then 2 else -1

def before {k : Bool} (r : Row) (e : Edge k) := unit (r.val e.1) e.2

def after {k : Bool} (r : Row) (e : Edge k) := fixed (size k e.1) (r.val e.1) e.2

def side (k : Bool) (r : Row) (i : Fin 3) := raw (size k i) (r.val i)

def excess (k : Bool) (r : Row) (i : Fin 3) := side k r i - side k r (i-1)

def level (k : Bool) (r : Row) (i : Fin 3) := excess k r i % 3

def zero (k : Bool) (r : Row) := ∀ i, level k r i = 0

instance (k : Bool) (r : Row) : Decidable (zero k r) := by unfold zero;infer_instance

theorem counts : ∀ k : Bool, (rows k).Nodup ∧ (rows k).length = (if k then 80 else 54) := by
  decide +kernel

theorem nine : ∀ k : Bool, ∀ i j : Fin 3, ∃ r ∈ rows k,
    level k r 0 = i ∧ level k r 1 = j ∧ level k r 2 = ((-i-j : Fin 3) : ℕ) := by
  decide +kernel

end ThreeSample

end
end Xu
