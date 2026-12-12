import XuGraph.Chapter01.Relations
import XuGraph.Chapter01.Degrees
import XuGraph.Chapter01.Counting
import Mathlib.Data.Matrix.Mul

namespace Xu
open Finset Matrix
variable {V E : Type*} [DecidableEq V]

def UGraph.endpointMatrix (G : UGraph V E) : Matrix V E ℕ :=
  Matrix.of fun x e => multiplicity x (G.ends e)

theorem UGraph.incidence_eq_endpoint (G : UGraph V E) (h : ∀ e, ¬G.Loop e) :
    G.incidence = G.endpointMatrix := by
  ext x e
  have ne := h e
  unfold Loop at ne
  simp only [incidence,endpointMatrix,of_apply]
  generalize G.ends e = a at *
  induction a using Sym2.inductionOn with
  | _ u v =>
    simp only [Sym2.mk_isDiag_iff] at ne
    simp only [Sym2.mem_iff,multiplicity,Sym2.lift_mk]
    split_ifs <;> first | rfl | grind

theorem UGraph.endpoint_col [Fintype V] (G : UGraph V E) (e : E) :
    ∑ x, G.endpointMatrix x e = 2 := multiplicity_sum _

theorem UGraph.endpoint_row [Fintype E] (G : UGraph V E) (x : V) :
    ∑ e, G.endpointMatrix x e = G.degree x := rfl

variable [Fintype E]

def DGraph.representation (D : DGraph V E) := (D.adjMatrix,D.incidence)
def UGraph.representation (G : UGraph V E) := (G.adjMatrix,G.incidence)

theorem DGraph.incidence_row (D : DGraph V E) (h : ∀ e, ¬D.Loop e) (x : V) :
    (∑ e, max (D.incidence x e) 0) = (D.outDegree x : ℤ) ∧
    (∑ e, min (D.incidence x e) 0) = -(D.inDegree x : ℤ) := by
  simp only [incidence,of_apply,outDegree,inDegree,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,← sum_neg_distrib]
  constructor <;> apply sum_congr rfl <;> intro e _
  all_goals
    have ne : D.tail e ≠ D.head e := h e
    split_ifs <;> first | omega | grind

theorem DGraph.adj_entry (D : DGraph V E) (x y : V) :
    D.adjMatrix x y = ∑ e, if D.tail e = x ∧ D.head e = y then 1 else 0 := by
  simp only [adjMatrix,of_apply,Prod.ext_iff,tail,head]
  apply sum_congr rfl
  intro e _
  split_ifs <;> rfl

theorem DGraph.underlying_adjacency (D : DGraph V E) (x y : V) :
    D.underlying.adjMatrix x y = D.adjMatrix x y + D.adjMatrix y x := by
  rw [adj_entry,adj_entry,← sum_add_distrib]
  simp only [UGraph.adjMatrix,of_apply,underlying]
  apply sum_congr rfl
  intro e _
  simp only [Sym2.eq_iff]
  split_ifs <;> first | rfl | grind

theorem DGraph.adj_pos (D : DGraph V E) (x y : V) : 0 < D.adjMatrix x y ↔ D.Arc x y := by
  simp only [adjMatrix,of_apply,← Finset.card_filter,Finset.card_pos,Finset.Nonempty,
    mem_filter,mem_univ,true_and,Arc]

theorem UGraph.adj_pos (G : UGraph V E) (x y : V) : 0 < G.adjMatrix x y ↔ G.Adj x y := by
  let D := G.orient fun _ => false
  have eq : D.underlying = G := G.orient_valid _
  rw [← eq,D.underlying_adjacency,Nat.add_pos_iff_pos_or_pos,D.adj_pos,D.adj_pos]
  simp only [Adj,DGraph.underlying,Sym2.eq_iff,DGraph.Arc,Prod.ext_iff,DGraph.head,DGraph.tail]
  grind

variable [Fintype V]

theorem DGraph.adj_row (D : DGraph V E) (x : V) :
    ∑ y, D.adjMatrix x y = D.outDegree x := by
  simp only [adj_entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : D.tail e = x <;> simp [h]

theorem DGraph.adj_col (D : DGraph V E) (y : V) :
    ∑ x, D.adjMatrix x y = D.inDegree y := by
  simp only [adj_entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : D.head e = y <;> simp [h]

theorem DGraph.adj_total (D : DGraph V E) :
    ∑ x, ∑ y, D.adjMatrix x y = D.size := by
  simp only [adj_row,D.degree_sums.1]

theorem UGraph.adj_row (G : UGraph V E) (x : V) :
    ∑ y, G.adjMatrix x y = G.degree x := by
  let D := G.orient fun _ => false
  have eq : D.underlying = G := G.orient_valid _
  rw [← eq,D.underlying_degree]
  simp only [D.underlying_adjacency,sum_add_distrib,D.adj_row,D.adj_col,DGraph.degree]

theorem UGraph.adj_col (G : UGraph V E) (y : V) :
    ∑ x, G.adjMatrix x y = G.degree y := by
  simp_rw [G.adjMatrix_symm _ y]
  exact G.adj_row _

theorem UGraph.adj_total (G : UGraph V E) :
    ∑ x, ∑ y, G.adjMatrix x y = 2 * G.size := by
  simp only [adj_row,G.handshaking]

end Xu
