import XuGraph.Chapter01.GraphSpectrum
import XuGraph.Chapter01.Tournaments
import XuGraph.Chapter01.Operations

namespace Xu
open Matrix Finset Spectrum

variable {V W E : Type*} [DecidableEq V] [DecidableEq W]

def Spectrum.IsLargest [Fintype V] (A : Matrix V V ℕ) (r : ℝ) :=
  0 ≤ r ∧ (r:ℂ) ∈ Spectrum.spectrum A ∧ ∀ z ∈ Spectrum.spectrum A, ‖z‖ ≤ r

namespace UGraph

variable (G : UGraph V E) [Fintype E]

theorem simple_adj_value (h : G.Simple) (x y : V) :
    G.adjMatrix x y = 0 ∨ G.adjMatrix x y = 1 := by
  by_cases a : G.Adj x y
  · right
    obtain ⟨e,he⟩ := a
    have ne : x ≠ y := fun eq => h.1 e (by rw [Loop,he,Sym2.mk_isDiag_iff];exact eq)
    have eq (i) : G.ends i = s(x,y) ↔ i = e := by rw [← he];exact h.2.eq_iff
    simp only [adjMatrix,Matrix.of_apply,if_neg ne,← card_filter]
    apply card_eq_one.mpr
    refine ⟨e,?_⟩
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact eq i
  exact .inl (Nat.eq_zero_of_not_pos (mt (G.adj_pos x y).mp a))

theorem simple_diag (h : G.Simple) (x : V) : G.adjMatrix x x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨e,he⟩ := (G.adj_pos x x).mp pos
  exact h.1 e (by rw [Loop,he,Sym2.mk_isDiag_iff])

variable [Fintype V]

theorem complete_matrix (h : G.Complete) : liftNat G.adjMatrix + 1 = J V := by
  ext x y
  rw [Matrix.add_apply,lift_entry,one_apply,J,of_apply]
  split
  next eq => subst y;simp [G.simple_diag h.1]
  next ne =>
    have val := (G.simple_adj_value h.1 x y).resolve_left ((G.adj_pos x y).mpr (h.2 x y ne)).ne'
    simp [val]

theorem complete_spectrum (h : G.Complete) :
    Spectrum.spectrum G.adjMatrix = ((G.order : ℂ)-1) ::ₘ
      Multiset.replicate (G.order - 1) (-1) := by
  haveI := G.vertices
  let d := G.order-1
  have pos : 1 ≤ G.order := Fintype.card_pos
  have cast : (d:ℂ) = (G.order:ℂ)-1 := by unfold d;rw [Nat.cast_sub pos,Nat.cast_one]
  have reg (i) : (∑ j, G.adjMatrix i j) = d := (G.adj_row i).trans (G.complete_degree h i)
  have zeros (r) (m : r ∈ Spectrum.spectrum G.adjMatrix) (ne : r ≠ d) : r+1 = 0 := by
    obtain ⟨v,nz,eig⟩ := eigenpair (liftNat G.adjMatrix) m
    apply scalar_J reg ne nz eig
    rw [← G.complete_matrix h,add_mulVec,eig,one_mulVec,add_smul,one_smul]
  have sum : ((Spectrum.spectrum G.adjMatrix).map (fun r => r+1)).sum = (d:ℂ)+1 := by
    rw [Spectrum.spectrum,characteristic,Multiset.sum_map_add,Multiset.map_const',
      Multiset.sum_replicate,Multiset.map_id',root_count,nsmul_eq_mul,
      ← Matrix.trace_eq_sum_roots_charpoly,Matrix.trace,cast]
    simp [lift_entry,G.simple_diag h.1,order]
  obtain ⟨s,eq,ne⟩ := unique_term _ (d:ℂ) (fun r => r+1) sum (by simp [cast,order]) zeros
  rw [eq,cast]
  congr 1
  apply Multiset.eq_replicate.mpr
  have card : (Spectrum.spectrum G.adjMatrix).card = G.order := root_count _
  rw [eq,Multiset.card_cons] at card
  refine ⟨by omega,fun r m => ?_⟩
  have e := zeros r (by rw [eq];exact Multiset.mem_cons_of_mem m) (fun e => ne (e ▸ m))
  exact eq_neg_of_add_eq_zero_left e

section
variable (V W : Type*) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
  [DecidableEq V] [DecidableEq W]

theorem biclique_matrix (x y : V ⊕ W) :
    liftNat (completeBipartite V W).adjMatrix x y =
      Sum.elim (fun _ => Sum.elim (fun _ => 0) (fun _ => 1))
        (fun _ => Sum.elim (fun _ => 1) (fun _ => 0)) x y := by
  cases x <;> cases y <;>
    simp [lift_entry,adjMatrix,completeBipartite,ite_and,Fintype.sum_prod_type]

end
end UGraph
end Xu
