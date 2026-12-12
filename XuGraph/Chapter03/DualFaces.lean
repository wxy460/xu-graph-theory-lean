import XuGraph.Chapter03.DualObstructions
import XuGraph.Chapter03.DualDimensions

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E} [Fintype E]

theorem bipartite_iff_cut_all : G.Bipartite ↔ Nontrivial V ∧ G.CutEdges univ := by
  classical
  constructor
  · intro b
    refine ⟨G.parts_nontrivial b,?_⟩
    obtain ⟨f,_,v⟩ := b
    refine ⟨{x | f x},fun e => iff_of_true (mem_univ _) ?_⟩
    rw [G.sides (G.at_pair e).symm]
    have n := v _ _ ⟨e,(G.at_pair e).symm⟩
    simp only [Set.mem_setOf_eq]
    cases h : f (G.startAt e) <;> cases k : f (G.finishAt e) <;> simp_all
  rintro ⟨nt,U,h⟩
  apply G.bipartite_of_coloring (fun x => decide (x ∈ U))
  rintro x y ⟨e,t⟩
  have n := (G.sides t).mp ((h e).mp (mem_univ _))
  simpa using n

namespace Representation
variable [Fintype V] (R : G.PlaneGraph)

theorem dual_bipartite [DecidableEq V] :
    R.dual.Bipartite ↔ 2 ≤ R.faceCount ∧ G.EvenGraph := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  rw [bipartite_iff_cut_all,← R.dual_even_cut,faceCount,Nat.card_eq_fintype_card]
  have a : Nontrivial R.Face ↔ 2 ≤ Fintype.card R.Face :=
    Fintype.one_lt_card_iff_nontrivial.symm
  exact and_congr a Iff.rfl

theorem even_dual [DecidableEq R.Face] :
    G.Bipartite ↔ Nontrivial V ∧ R.dual.EvenGraph := by
  rw [bipartite_iff_cut_all,R.dual_cut_even]
  rfl

theorem singleton_dual :
    singletonGraph.EvenGraph ∧ ¬singletonMap.dual.Bipartite := by
  have h : singletonGraph.Connected := fun _ _ => .refl
  have m := singletonMap.euler h
  rw [show singletonGraph.order = 1 by decide,show singletonGraph.size = 0 by decide] at m
  rw [singletonMap.dual_bipartite]
  refine ⟨fun v => ?_,fun t => ?_⟩
  · simp [degree]
  omega

theorem dual_adj (U W : R.Face) (d : U ≠ W) :
    R.dual.Adj U W ↔ ∃ e, e ∈ R.boundary U ∧ e ∈ R.boundary W := by
  simp only [← R.dual_inc]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,by simp [Inc,h]⟩
  rintro ⟨e,h,k⟩
  refine ⟨e,?_⟩
  simp only [Inc,← R.dual.at_pair e,Sym2.mem_iff] at h k
  rw [← R.dual.at_pair,Sym2.eq_iff]
  grind

theorem five_faces (f : Fin 5 ↪ R.Face) :
    ∃ i j, i ≠ j ∧ Disjoint (R.boundary (f i)) (R.boundary (f j)) := by
  by_contra! h
  apply R.dual_no_wagner.no_kuratowski.1
  refine ContainsSubdivision.of_adj .refl Grid.k5_complete.1 f ?_
  intro i j a
  have d := distinct_adj Grid.k5_complete.1 a
  exact (R.dual_adj _ _ (f.injective.ne d)).mpr (Set.not_disjoint_iff.mp (h i j d))

end Representation
end Xu.UGraph
