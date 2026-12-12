import XuGraph.Chapter01.Cuts

open Finset
namespace Xu

def doubledCycle : DGraph (Fin 3) (Fin 3 × Bool) :=
  ⟨inferInstance, fun e => (e.1, e.1 + 1)⟩

theorem doubledCycle_degrees :
    (∀ e, ¬ doubledCycle.Loop e) ∧
    2 ≤ doubledCycle.minOut ∧ 2 ≤ doubledCycle.minIn := by
  have each : ∀ x, doubledCycle.outDegree x = 2 ∧ doubledCycle.inDegree x = 2 := by
    unfold DGraph.outDegree DGraph.inDegree
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, doubledCycle, DGraph.tail, DGraph.head]
    decide
  have noLoop : ∀ e, ¬ doubledCycle.Loop e := by
    unfold DGraph.Loop
    decide
  exact ⟨noLoop, le_inf' (univ_nonempty (α := Fin 3)) _ (fun x _ => (each x).1.ge), le_inf' (univ_nonempty (α := Fin 3)) _ (fun x _ => (each x).2.ge)⟩

theorem doubledCycle_neighbors :
    let D := doubledCycle
    let S : Set (Fin 3) := {0}
    S.Nonempty ∧ S ≠ Set.univ ∧
      S ∪ D.outNeighbors S ≠ Set.univ ∧ (S ∪ D.outNeighbors S).ncard < D.minOut + 1 ∧
      S ∪ D.inNeighbors S ≠ Set.univ ∧ (S ∪ D.inNeighbors S).ncard < D.minIn + 1 := by
  intro D S
  have hout : S ∪ D.outNeighbors S ⊆ ({0,1} : Set (Fin 3)) := by
    rintro y (h | ⟨⟨x,b⟩,h,rfl⟩)
    · exact Or.inl h
    · have hx : x = 0 := h.1
      subst x
      exact Or.inr rfl
  have hin : S ∪ D.inNeighbors S ⊆ ({0,2} : Set (Fin 3)) := by
    rintro y (h | ⟨⟨x,b⟩,h,rfl⟩)
    · exact Or.inl h
    · have hx : x + 1 = 0 := h.2
      exact Or.inr ((by decide : ∀ x : Fin 3, x + 1 = 0 → x = 2) x hx)
  have h1 := Set.ncard_le_ncard hout
  have h2 := Set.ncard_le_ncard hin
  rw [Set.ncard_pair (by decide)] at h1 h2
  obtain ⟨_,ho,hi⟩ := doubledCycle_degrees
  have univ : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
  refine ⟨Set.singleton_nonempty _, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have h : (1 : Fin 3) ∈ S := e.symm ▸ Set.mem_univ _
    exact (by decide : (1 : Fin 3) ≠ 0) h
  · intro e; rw [e,univ] at h1; omega
  · exact h1.trans_lt (Nat.lt_succ_of_le ho)
  · intro e; rw [e,univ] at h2; omega
  · exact h2.trans_lt (Nat.lt_succ_of_le hi)

end Xu
