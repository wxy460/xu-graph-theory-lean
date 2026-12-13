import XuGraph.Chapter01.BalancedOrientation
import XuGraph.Chapter02.CutSize
import XuGraph.Chapter04.OppositeRoutes

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]

namespace UGraph
variable (G : UGraph V E) {w : V → ℕ}

theorem prescribe_tails (total : ∑ x, w x = G.size)
    (enough : ∀ S, (G.internalEdges S).card ≤ ∑ x ∈ S, w x) :
    ∃ f : E ≃ Σ x, Fin (w x), ∀ e, G.Inc e (f e).1 := by
  let T := fun e => univ.filter (fun p : Σ x, Fin (w x) => G.Inc e p.1)
  have hall (A : Finset E) : #A ≤ #(A.biUnion T) := by
    let S := univ.filter (fun x => ∃ e ∈ A, G.Inc e x)
    have sub : A ⊆ G.internalEdges S := by
      intro e m
      simp only [internalEdges,mem_filter,mem_univ,true_and]
      exact fun x h => mem_filter.mpr ⟨mem_univ x,e,m,h⟩
    have slots : A.biUnion T = univ.filter (fun p : Σ x, Fin (w x) => p.1 ∈ S) := by
      ext p
      simp [S,T]
    apply (card_le_card sub).trans
    apply (enough S).trans
    rw [slots,card_filter,Fintype.sum_sigma]
    apply le_of_eq
    calc
      _ = ∑ x, if x ∈ S then w x else 0 := by rw [← sum_filter];simp
      _ = _ := by
        apply sum_congr rfl
        intro x _
        by_cases i : x ∈ S <;> simp [i]
  obtain ⟨f,i,p⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have c : Fintype.card E = Fintype.card (Σ x, Fin (w x)) := by
    simp [Fintype.card_sigma,total,size]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨i,c⟩),
    fun e => (mem_filter.mp (p e)).2⟩

theorem prescribe_outdegree [DecidableEq V] (total : ∑ x, w x = G.size)
    (enough : ∀ S, (G.internalEdges S).card ≤ ∑ x ∈ S, w x) :
    ∃ D : DGraph V E, G.IsOrientation D ∧ ∀ x, D.outDegree x = w x := by
  obtain ⟨f,inc⟩ := G.prescribe_tails total enough
  let D : DGraph V E := ⟨G.vertices,fun e => ((f e).1,Sym2.Mem.other (inc e))⟩
  refine ⟨D,?_,fun x => ?_⟩
  · apply UGraph.ext
    funext e
    exact Sym2.other_spec (inc e)
  unfold DGraph.outDegree
  rw [Fintype.sum_equiv f (fun e => if D.tail e = x then 1 else 0)
    (fun p => if p.1 = x then 1 else 0) (fun _ => rfl),Fintype.sum_sigma]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp
  intro y _ ne
  simp [ne]

end UGraph

omit [Fintype V] in
theorem DGraph.sum_out_internal [DecidableEq V] (D : DGraph V E) (S : Finset V) :
    ∑ x ∈ S, D.outDegree x = (D.underlying.internalEdges S).card + D.outSize S := by
  have u := D.underlying.cut_degree_sum S
  simp_rw [D.underlying_degree,DGraph.degree] at u
  rw [sum_add_distrib,D.underlying_cut_size] at u
  have t := D.cut_balance S
  omega

end Xu
