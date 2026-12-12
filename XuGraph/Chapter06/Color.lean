import XuGraph.Chapter01.Graphs
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Finite

open Finset
namespace Xu

variable {V E : Type*}

namespace UGraph

variable (G : UGraph V E)

def Proper (k : ℕ) (c : V → Fin k) := ∀ x y, G.Adj x y → c x ≠ c y

def Colorable (k : ℕ) := ∃ c, G.Proper k c

def HasChromaticNumber (k : ℕ) := IsLeast {i | G.Colorable i} k

def EdgeColoring (k : ℕ) (c : E → Fin k) := ∀ e f, G.EdgeAdj e f → c e ≠ c f

def EdgeColorable (k : ℕ) := ∃ c, G.EdgeColoring k c

def HasChromaticIndex (k : ℕ) := IsLeast {i | G.EdgeColorable i} k

end UGraph

namespace Simple

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem greedy (S : Finset V) :
    ∃ c : V → Fin (G.maxDegree + 1), ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert v S _ ih =>
    obtain ⟨c, hc⟩ := ih
    have hcard : #((G.neighborFinset v).image c) < #(univ : Finset (Fin (G.maxDegree + 1))) := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (by
        rw [G.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree v))
    obtain ⟨a, _, fresh⟩ := exists_mem_notMem_of_card_lt_card hcard
    have avoid (y : V) (hy : G.Adj v y) : a ≠ c y := by
      intro eq
      exact fresh (mem_image.mpr ⟨y, (G.mem_neighborFinset v y).mpr hy, eq.symm⟩)
    refine ⟨fun x => if x = v then a else c x, ?_⟩
    intro x hx y hy adj
    by_cases xv : x = v
    · subst x
      simpa [adj.ne.symm] using avoid y adj
    by_cases yv : y = v
    · subst y
      simpa [xv] using (avoid x adj.symm).symm
    simpa [xv, yv] using hc x ((mem_insert.mp hx).resolve_left xv)
      y ((mem_insert.mp hy).resolve_left yv) adj

theorem chromatic_bound : G.chromaticNumber ≤ ↑(G.maxDegree + 1) := by
  apply SimpleGraph.Colorable.chromaticNumber_le
  obtain ⟨c, hc⟩ := greedy G univ
  exact ⟨SimpleGraph.Coloring.mk c (fun {x y} h => hc x (mem_univ x) y (mem_univ y) h)⟩

end Simple

end Xu
