import XuGraph.Chapter07.SwapHexagons

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

namespace Diagram

def template (i : Fin 6) : SimpleGraph (Fin 4) :=
  ([splitGraph 4 1, SimpleGraph.pathGraph 4, splitGraph 4 2, SimpleGraph.cycleGraph 4,
    ⊤,splitGraph 4 3] : List (SimpleGraph (Fin 4))).get i

def select (i : Fin 6) : Fin 64 := ([7,41,30,45,63,52] : List (Fin 64)).get i

theorem included (m j : Fin 6) : j ∈ Table.options (select m) ↔
    Table.step j ∈ generators (template m) := by
  rw [Table.step,original]
  fin_cases m
  · change _ ↔ (_ < _ ∧ _ ≤ _) ∨ (_ < _ ∧ _ ≤ _)
    revert j; decide +kernel
  · change _ ↔ (SimpleGraph.pathGraph 4).Adj _ _
    rw [SimpleGraph.pathGraph_adj]
    revert j; decide +kernel
  · change _ ↔ (_ < _ ∧ _ ≤ _) ∨ (_ < _ ∧ _ ≤ _)
    revert j; decide +kernel
  · change _ ↔ (SimpleGraph.cycleGraph 4).Adj _ _
    rw [SimpleGraph.cycleGraph_adj']
    revert j; decide +kernel
  · change _ ↔ (Table.edge j).1 ≠ (Table.edge j).2
    revert j; decide +kernel
  · change _ ↔ (_ < _ ∧ _ ≤ _) ∨ (_ < _ ∧ _ ≤ _)
    revert j; decide +kernel

theorem listed (m : Fin 6) (p : Four.Sym) : p ∈ generators (template m) ↔
    ∃ j ∈ Table.options (select m), Table.step j = p := by
  constructor
  · intro t
    obtain ⟨i,rfl⟩ := (Table.all_steps p).mp (just _ _ t)
    exact ⟨i,(included _ _).mpr t,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact (included _ _).mp h

theorem picture (m : Fin 6) (i k : Fin 24) :
    (fromGraph (template m)).Adj (Four.element i) (Four.element k) ↔
      ∃ j ∈ Table.options (select m), (Table.row i)[j.val+1]? =
        some (Table.digits (Four.element k)) := by
  rw [fromGraph,adjacent,listed]
  simp only [Table.table,eq_inv_mul_iff_mul_eq]

theorem count_links : ∀ m : Fin 6, 24 * (Table.options (select m)).length =
    2 * ([36,36,48,48,72,36] : List ℕ).get m := by decide +kernel

theorem square : (generalized 4 2).Isomorphic (modified 4) := by
  rw [generalized,modified,fromGraph_iso]
  refine ⟨swap 1 2,fun {x y} => ?_⟩
  change (SimpleGraph.cycleGraph 4).Adj (swap 1 2 x) (swap 1 2 y) ↔
    (x.val < 2 ∧ 2 ≤ y.val) ∨ (y.val < 2 ∧ 2 ≤ x.val)
  rw [SimpleGraph.cycleGraph_adj']
  revert x y
  decide +kernel

end Diagram

end Swaps

end Cayley

end
end Xu
