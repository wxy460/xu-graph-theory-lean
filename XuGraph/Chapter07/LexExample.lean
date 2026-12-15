import XuGraph.Chapter07.LexSimple
import XuGraph.Chapter07.LexCayley

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace LexProduct

namespace Example
open Replacement (clique is_clique)
open Replacement.Figure726

def full := graph (clique A) (clique B)

theorem all_edges : full.Complete := complete (is_clique A) (is_clique B)

theorem parameters : full.order = 12 ∧ full.size = 66 ∧ full.Regular 11 := by
  have h : full.Regular 11 := full.complete_degree all_edges
  have o : full.order = 12 := by simp [UGraph.order,A,B]
  have t := full.regular_count h
  rw [o] at t
  exact ⟨o,by omega,h⟩

theorem subset :
    ∃ L : Subgraph full.Inc, L.Spanning ∧ L.Proper ∧ product.Isomorphic (full.restrict L) := by
  obtain ⟨L,s,e,i⟩ := problem748a ports (clique B)
  refine ⟨L,s,.inr ?_,i⟩
  intro h
  have sur := Set.range_eq_univ.mp (e.symm.trans h)
  have t := Fintype.card_le_of_surjective _ sur
  change full.size ≤ product.size at t
  rw [parameters.2.1,Replacement.Figure726.parameters.2.1] at t
  omega

def kind (p q : T) : ℕ :=
  if p = q then 0 else if p.1 = q.1 then 1 else if bridge p = q then 2 else 3

theorem full_iff (p q : T) : full.Adj p q ↔ kind p q ≠ 0 := by
  have eq : full.Adj p q ↔ p ≠ q := by
    refine ⟨?_,all_edges.2 p q⟩
    rintro ⟨e,h⟩ rfl
    apply all_edges.1.1 e
    rw [UGraph.Loop,h]
    rfl
  rw [eq]
  unfold kind
  split_ifs <;> simp_all

theorem kept (p q : T) : product.Adj p q ↔ kind p q = 1 ∨ kind p q = 2 := by
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := q
  rw [members]
  revert x i y j
  decide +kernel

theorem new_edges (p q : T) :
    kind p q = 3 ↔ full.Adj p q ∧ ¬product.Adj p q := by
  rw [full_iff,kept]
  have t : kind p q ≤ 3 := by unfold kind; split_ifs <;> decide
  omega

def points : List T := (List.finRange 4).flatMap fun x => (List.finRange 3).map (x,·)
def matrix : List (List ℕ) := points.map fun p => points.map (kind p)
def index (p : T) : ℕ := p.1.val * 3 + p.2.val
theorem entry (p q : T) : (matrix[index p]?).bind (·[index q]?) = some (kind p q) := by
  revert p q
  decide +kernel

end Example

end LexProduct

end
end Xu
