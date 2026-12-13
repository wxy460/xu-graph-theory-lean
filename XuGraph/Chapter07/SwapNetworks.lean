import XuGraph.Chapter07.SwapCount
import XuGraph.Chapter07.CayleyUndirected
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

variable [Fintype V]

def fromGraph (G : SimpleGraph V) := network (just G)

theorem fromGraph_adj (G : SimpleGraph V) (p q : Perm V) :
    (fromGraph G).Adj p q ↔ ∃ x y, G.Adj x y ∧ q = p * swap x y := by
  rw [fromGraph,adjacent,generators,mem_filter,and_iff_right (mem_univ _)]
  simp only [eq_inv_mul_iff_mul_eq,eq_comm (a := q)]

theorem generated_size (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(generators G) = #G.edgeFinset := by
  have s := size (just G)
  rw [← s,SimpleGraph.edgeFinset_card,SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,recover]

def Specification (G : SimpleGraph V) (d : ℕ) :=
  (fromGraph G).Simple ∧ (fromGraph G).order = (Fintype.card V).factorial ∧
  (fromGraph G).Connected ∧ (fromGraph G).Regular d ∧
  (fromGraph G).VertexTransitive ∧ (fromGraph G).Bipartite

theorem properties [Nontrivial V] (G : SimpleGraph V) (c : G.Connected)
    (h : #(generators G) = n) : Specification G n := by
  subst n
  refine ⟨UGraph.asGraph_simple _,count _,?_,network_reg _ _,graph_transitive _ _,bipartite _⟩
  rw [fromGraph,connected,recover]
  exact c

def splitGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val < k ∧ k ≤ j.val) ∨ (j.val < k ∧ k ≤ i.val)
  symm := fun _ _ h => h.symm
  loopless := ⟨fun x h => by rcases h with h|h <;> omega⟩

variable {k : ℕ}

theorem split_connected (h : 0 < k) (l : k < n) : (splitGraph n k).Connected := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨k,l⟩
  have edge : (splitGraph n k).Adj a b := .inl ⟨h,le_rfl⟩
  have t (x : Fin n) : (splitGraph n k).Reachable a x := by
    by_cases f : x.val < k
    · exact edge.reachable.trans (SimpleGraph.Adj.reachable (.inr ⟨f,le_rfl⟩))
    exact SimpleGraph.Adj.reachable (.inl ⟨h,le_of_not_gt f⟩)
  have : Nonempty (Fin n) := ⟨a⟩
  exact ⟨fun x y => (t x).symm.trans (t y)⟩

theorem split_size (l : k < n) : #(generators (splitGraph n k)) = k * (n-k) := by
  let i : Fin n := ⟨k,l⟩
  have c : #(Iio i ×ˢ (Iio i)ᶜ) = k * (n-k) := by
    rw [card_product,card_compl,Fin.card_Iio,Fintype.card_fin]
  rw [← c,eq_comm]
  have u (x y : Fin n) : (x,y) ∈ Iio i ×ˢ (Iio i)ᶜ ↔ x.val < k ∧ k ≤ y.val := by
    simp [Fin.lt_def,i]
  refine card_bij (fun p _ => swap p.1 p.2) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    exact (original _ x y).mpr (.inl ((u _ _).mp h))
  · rintro ⟨x,y⟩ h ⟨z,w⟩ e q
    have m := (u _ _).mp h
    have p := (u _ _).mp e
    have d : x ≠ y := fun eq => (not_lt_of_ge m.2) (eq ▸ m.1)
    rcases same_endpoints d q with r|r
    · exact Prod.ext r.1 r.2
    have qw : x = w := r.1
    exact (not_lt_of_ge p.2 (qw ▸ m.1)).elim
  intro p h
  obtain ⟨x,y,_,rfl⟩ := just _ _ h
  have b := (original _ x y).mp h
  rcases b with t|t
  · exact ⟨(x,y),(u _ _).mpr t,rfl⟩
  exact ⟨(y,x),(u _ _).mpr t,swap_comm _ _⟩

end Swaps

end Cayley

end
end Xu
