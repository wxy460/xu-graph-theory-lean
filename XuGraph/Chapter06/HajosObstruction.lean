import XuGraph.Chapter06.SubdivisionCost
import XuGraph.Chapter06.HajosGraph

namespace Xu.Hajos
open UGraph Finset
variable (f : Fin 13 ↪ Point)

def part (i : Fin 5) := univ.filter fun x => (f x).1 = i

theorem part_le (i : Fin 5) : #(part f i) ≤ 5 := by
  have a : #(part f i) ≤ #(univ : Finset (Fin 5)) := by
    apply card_le_card_of_injOn fun x => (f x).2
    · exact fun _ _ => mem_univ _
    intro x m y n e
    exact f.injective (Prod.ext ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm) e)
  simpa using a

def forward := univ.biUnion fun i => part f i ×ˢ part f (i+1)

theorem forward_gap {p : Fin 13 × Fin 13} (a : p ∈ forward f) :
    (f p.1).1 + 1 = (f p.2).1 := by
  obtain ⟨i,_,m⟩ := mem_biUnion.mp a
  obtain ⟨j,k⟩ := mem_product.mp m
  rw [(mem_filter.mp j).2,(mem_filter.mp k).2]

theorem forward_count : 15 ≤ #(forward f) := by
  have s : ∑ i, #(part f i) = 13 :=
    (sum_classes (fun x => (f x).1)).trans (Fintype.card_fin _)
  have p : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun i => part f i ×ˢ part f (i+1)) := by
    intro i _ j _ d
    exact disjoint_left.mpr fun _ a b => d ((mem_filter.mp (mem_product.mp a).1).2.symm.trans
      (mem_filter.mp (mem_product.mp b).1).2)
  rw [forward,card_biUnion p]
  simp only [card_product,Fin.sum_univ_five] at s ⊢
  let c (i) : Fin 6 := ⟨_,Nat.lt_succ_of_le (part_le f i)⟩
  exact five_counts (c 0) (c 1) (c 2) (c 3) (c 4) s

theorem missing (P : Finset (Fin 13 × Fin 13))
    (h : ∀ x y, x ≠ y → ¬graph.Adj (f x) (f y) → (x,y) ∈ P) : 30 ≤ #P := by
  let Q := (forward f).image Prod.swap
  have b (p : Fin 13 × Fin 13) (m : p ∈ forward f) : p ∈ P ∧ p.swap ∈ P := by
    have a := forward_gap f m
    have d : p.1 ≠ p.2 := by
      intro e
      rw [e] at a
      exact (show ∀ x : Fin 5, x+1 ≠ x by decide) _ a
    exact ⟨h _ _ d (fun e => ((adj _ _).mp e).2 (.inl a)),
      h _ _ d.symm (fun e => ((adj _ _).mp e).2 (.inr a))⟩
  have r : Disjoint (forward f) Q := by
    apply disjoint_left.mpr
    intro x m n
    obtain ⟨y,j,rfl⟩ := mem_image.mp n
    exact (show ∀ i k : Fin 5, i+1 = k → k+1 ≠ i by decide) _ _ (forward_gap f j)
      (forward_gap f m)
  have u : forward f ∪ Q ⊆ P := by
    intro x m
    rcases mem_union.mp m with a|a
    · exact (b x a).1
    obtain ⟨y,j,rfl⟩ := mem_image.mp a
    exact (b y j).2
  have a := card_le_card u
  rw [card_union_of_disjoint r,show Q = _ from rfl,card_image_of_injective _ Prod.swap_injective] at a
  have := forward_count f
  omega

abbrev complete := asGraph (⊤ : SimpleGraph (Fin 13))

theorem no_subdivision : ¬ graph.ContainsSubdivision complete := by
  intro h
  obtain ⟨g,P,b,p⟩ := h.missing_pairs
  have n := missing g P (fun x y d => p x y ((asGraph_adj _ x y).mpr d))
  rw [Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin] at b
  omega

theorem counterexample : graph.Simple ∧ graph.HasChromaticNumber 13 ∧
    complete.Complete ∧ ¬graph.ContainsSubdivision complete :=
  ⟨asGraph_simple _,thirteen,⟨asGraph_simple _,fun x y d => (asGraph_adj _ x y).mpr d⟩,no_subdivision⟩

end Xu.Hajos
