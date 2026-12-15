import XuGraph.Chapter07.ReplacementTetrahedron
import XuGraph.Chapter07.ReplacementSharp

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

namespace Figure726

def index (p : T) : Fin 12 := ⟨3*p.1.val + p.2.val, by
  have h : p.1.val < 4 := p.1.isLt
  have i : p.2.val < 3 := p.2.isLt
  omega⟩

theorem numbering_order : Function.Bijective index := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

def row : List (ℕ × ℕ) :=
  [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8),(9,10),(9,11),(10,11),
    (0,3),(1,11),(2,6),(4,7),(5,10),(8,9)]

theorem format : row.Nodup ∧ ∀ p ∈ row, p.1 < p.2 ∧ p.2 < 12 := by decide +kernel

theorem adjacent (a b : T) : product.Adj a b ↔
    ((index a).val,(index b).val) ∈ row ∨ ((index b).val,(index a).val) ∈ row := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  rw [members]
  revert x i y j
  decide +kernel

theorem edge_eq : product.edgeConnectivity = 3 := by
  have c : (clique A).Connected := by
    intro x y
    by_cases h : x = y
    · subst x;exact .refl
    exact .single (clique_adj.mpr h)
  rw [product,finish_complete ports _ (is_clique A).1.1 c (is_clique B),
    ((clique A).complete_connectivity (is_clique A)).2]
  rfl

def crossing (k : ℕ) := row.filter fun p => k.testBit p.1 != k.testBit p.2

def best (j : ℕ) := (((List.range 64).map (fun i => j*64+i))).filter fun k =>
  (crossing k).length == 3

def minima := (List.range 32).flatMap best

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem count : minima = [1,2,4,7,8,16,32,56,64,128,256,448,511,512,1024,2047] := by
  decide +kernel

end Figure726

end Replacement

end
end Xu
