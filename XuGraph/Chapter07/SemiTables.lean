import XuGraph.Chapter07.GrayGraph
import XuGraph.Chapter07.Folkman
import XuGraph.Chapter07.ProductAction

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def folkInc (x : Fin 5 × Bool) (i j : Fin 5) := x.1 = i ∨ x.1 = j

instance (x : Fin 5 × Bool) (i j : Fin 5) : Decidable (folkInc x i j) :=
  by unfold folkInc;infer_instance

def pairOf (i j : Fin 5) (h : i ≠ j) : (parts 5 1).edgeSet :=
  ⟨s((i,0),(j,0)),(parts 5 1).mem_edgeSet.mpr h⟩

theorem table_iff (x : Fin 5 × Bool) (i j : Fin 5) (h : i ≠ j) :
    folkInc x i j ↔ folkRel ((x.1,0),x.2,0) (pairOf i j h,0) := by
  change _ ↔ (x.1,(0 : Fin 1)) ∈ s((i,0),(j,0))
  simp [folkInc]

theorem all_pairs (e : (parts 5 1).edgeSet) : ∃ i j, ∃ h : i < j, pairOf i j h.ne = e := by
  obtain ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,h⟩ := Sym2.mk_surjective e.val
  obtain rfl := Subsingleton.elim (0 : Fin 1) a
  obtain rfl := Subsingleton.elim (0 : Fin 1) b
  have n : i ≠ j := ((parts 5 1).mem_edgeSet (v := (i,0)) (w := (j,0))).mp (by change s((i,0),(j,0)) = _ at h;rw [h];exact e.property)
  rcases n.lt_or_gt with l|l
  · exact ⟨i,j,l,Subtype.ext h⟩
  exact ⟨j,i,l,Subtype.ext (Sym2.eq_swap.trans h)⟩

def triples : List Gray.Line :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).flatMap fun j => (List.finRange 3).map fun k => (i,j,k)

def atTriple (x : Gray.Line) : Gray.Point := ![x.1,x.2.1,x.2.2]

theorem triples_all : (∀ x, x ∈ triples) ∧ (∀ v, ∃ i ∈ triples, atTriple i = v) ∧
    triples.Nodup ∧ (triples.map atTriple).Nodup := by decide +kernel

def grayRows := triples.map fun v => triples.map fun l => decide (Gray.onLine (atTriple v) l)

theorem grayRows_ok (x y : Fin 27) : (grayRows.get x)[y.val]? = some true ↔
    Gray.onLine (atTriple (triples.get x)) (triples.get y) := by
  revert x y;decide +kernel

end Flags

end
end Xu
