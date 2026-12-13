import XuGraph.Chapter05.Gallai
import XuGraph.Chapter05.IndependentValues
import Mathlib.Data.Fin.VecNotation

namespace Xu
open UGraph Set

namespace Figure59

def edges : Fin 10 → Fin 6 × Fin 6 :=
  ![(1,2),(2,3),(3,4),(4,5),(5,1),(0,1),(0,2),(0,3),(0,4),(0,5)]
def G : UGraph (Fin 6) (Fin 10) := ⟨inferInstance,fun e => s((edges e).1,(edges e).2)⟩
def first : Finset (Fin 6) := {0}
def second : Finset (Fin 6) := {1,3}

theorem no_loop : G.Loopless := by unfold Loopless Loop;decide +kernel

theorem limit {S : Set (Fin 6)} (i : G.Independent S) : S.ncard ≤ 2 := by
  by_cases t : S.Subsingleton
  · exact (ncard_le_one_iff_subsingleton.mpr t).trans (by decide)
  obtain ⟨x,h,y,m,d⟩ := not_subsingleton_iff.mp t
  have r : ∀ x y z, x ≠ y → ¬G.Adj x y → ¬G.Adj x z → ¬G.Adj y z → z = x ∨ z = y := by
    unfold Adj
    decide +kernel
  have q : S ⊆ {x,y} := fun z j => r x y z d (i.onSet _ h _ m) (i.onSet _ h _ j) (i.onSet _ m _ j)
  exact (ncard_le_ncard q).trans_eq (ncard_pair d)

theorem maximum : G.MaximumIndependent second ∧ G.independenceNumber = 2 := by
  have h : G.Independent second := by
    refine ⟨no_loop,⟨1,by decide⟩,?_⟩
    simp only [Finset.mem_coe,Adj]
    decide +kernel
  have a : G.MaximumIndependent second :=
    ⟨h,fun _ m => (limit m).trans_eq (by rw [ncard_coe_finset];decide)⟩
  exact ⟨a,a.number.trans (by rw [ncard_coe_finset];decide)⟩

theorem maximal : G.MaximalIndependent first ∧ ¬G.MaximumIndependent first := by
  have h : G.Independent first := by
    rw [first,Finset.coe_singleton]
    exact no_loop.single _
  have u : ∀ x ∉ first, G.Adj 0 x := by unfold Adj;decide +kernel
  refine ⟨(maximal_independent_iff h).mpr ?_,fun t => ?_⟩
  · exact fun x i r => r.onSet _ (mem_insert_of_mem _ (by decide)) _ (mem_insert _ _) (u _ i)
  have t := t.number.symm.trans maximum.2
  rw [ncard_coe_finset] at t
  exact (by decide : first.card ≠ 2) t

theorem complement : G.MinimalCover (first : Set _ )ᶜ ∧ G.MinimumCover (second : Set _)ᶜ ∧
    G.coverNumber = 4 := by
  refine ⟨maximal_iff_minimal.mp maximal.1,maximum_iff_minimum.mp maximum.1,?_⟩
  have t := gallai_vertices no_loop
  rw [maximum.2,Nat.card_fin] at t
  omega

end Figure59

namespace Figure510

def edges : Fin 7 → Fin 10 × Fin 10 := ![(0,4),(1,5),(2,6),(3,7),(4,8),(5,8),(6,9)]
def G : UGraph (Fin 10) (Fin 7) := ⟨inferInstance,fun e => s((edges e).1,(edges e).2)⟩
def M : Finset (Fin 7) := {0,1,2,3}
def U : Finset (Fin 10) := {8,9}
def left : Finset (Fin 7) := {0,1,2,3,4,6}
def right : Finset (Fin 7) := {0,1,2,3,5,6}

theorem no_loop : G.Loopless := by unfold Loopless Loop;decide +kernel

theorem matching : G.MaximumMatching M ∧ G.Unmatched M = U ∧ G.matchNumber = 4 := by
  have q : G.Matching M := FreeEdges.matching (by
    simp only [FreeEdges,Finset.mem_coe,Inc]
    decide +kernel) no_loop ⟨0,by decide⟩
  let T : Finset (Fin 10) := {4,5,6,7}
  have c : G.VertexCover T := Hits.cover (by
    simp only [Hits,T,Finset.mem_coe,Inc]
    decide +kernel) no_loop
  have k := (optimal_pair q c (by rw [ncard_coe_finset,ncard_coe_finset];unfold T;decide)).1
  refine ⟨k,?_,k.number.trans (by rw [ncard_coe_finset];decide)⟩
  apply Set.ext
  simp only [Unmatched,matchedPoints,mem_compl_iff,mem_setOf_eq,Saturated,Finset.mem_coe,Inc]
  decide +kernel

theorem covers : G.MinimumEdgeCover left ∧ G.MinimumEdgeCover right ∧ G.edgeCoverNumber = 6 := by
  have a : G.EdgeCover left := by
    refine ⟨⟨0,by decide⟩,fun x _ => ?_⟩
    exact (by unfold Saturated Inc;decide +kernel : ∀ x, G.Saturated left x) x
  have b : G.EdgeCover right := by
    refine ⟨⟨0,by decide⟩,fun x _ => ?_⟩
    exact (by unfold Saturated Inc;decide +kernel : ∀ x, G.Saturated right x) x
  have p := gallai_edges no_loop a.no_isolates
  rw [matching.2.2,Nat.card_fin] at p
  have q : G.edgeCoverNumber = 6 := by omega
  exact ⟨⟨a,fun _ t => le_trans (by rw [ncard_coe_finset,q];decide) t.bound⟩,
    ⟨b,fun _ t => le_trans (by rw [ncard_coe_finset,q];decide) t.bound⟩,q⟩

theorem choices (B : Set (Fin 7)) : G.MinimumEdgeCover B ↔ B = left ∨ B = right := by
  refine ⟨fun h => ?_,?_⟩
  · have v : ∀ e : Fin 7, e ≠ 4 → e ≠ 5 → ∃ x, ∀ f, G.Inc f x → e = f := by
      unfold Inc
      decide +kernel
    have t (e : Fin 7) (i : e ≠ 4) (j : e ≠ 5) : e ∈ B := by
      obtain ⟨x,r⟩ := v e i j
      obtain ⟨f,m,k⟩ := h.1.2 x trivial
      exact (r f k).symm ▸ m
    obtain ⟨e,m,w⟩ := h.1.2 8 trivial
    have u : ∀ e, G.Inc e 8 → e = 4 ∨ e = 5 := by unfold Inc;decide +kernel
    rcases u e w with rfl|rfl
    · left
      exact (eq_of_subset_of_ncard_le (fun i h => if a : i = 4 then a.symm ▸ m else
        t i a (by rintro rfl;exact (by decide : (5 : Fin 7) ∉ left) h))
        (h.2 _ covers.1.1)).symm
    right
    exact (eq_of_subset_of_ncard_le (fun i h => if a : i = 5 then a.symm ▸ m else
      t i (by rintro rfl;exact (by decide : (4 : Fin 7) ∉ right) h) a)
      (h.2 _ covers.2.1.1)).symm
  rintro (rfl|rfl)
  · exact covers.1
  exact covers.2.1

end Figure510
end Xu
