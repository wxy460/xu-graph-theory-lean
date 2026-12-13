import XuGraph.Chapter05.BergePath
import XuGraph.Chapter05.MatchTable

namespace Xu.Figure513
open UGraph Alternation Sum
open scoped symmDiff

abbrev I := Fin 5
abbrev E := Fin 11
def M : Finset E := {0,1,2,3}
def N : Finset E := {2,4,5,6,7}
def flipped : Finset E := {0,2,3,5,7}

def table : MatchTable 5 5 11 :=
  ⟨![(0,4),(1,3),(2,0),(3,2),(0,2),(1,1),(3,4),(4,3),(0,0),(2,2),(2,4)],N,∅⟩

abbrev G := table.G

def augment : G.Walk (inl 4) (inr 1) :=
  .cons (y := inr 3) 7 rfl (.cons (y := inl 1) 1 Sym2.eq_swap (.cons 5 rfl (.nil _)))

def square : G.Walk (inl 0) (inl 0) :=
  .cons (y := inr 4) 0 rfl (.cons (y := inl 3) 6 Sym2.eq_swap
    (.cons (y := inr 2) 3 rfl (.cons 4 Sym2.eq_swap (.nil _))))

theorem original : G.Matching M ∧ G.PerfectMatching N := by
  refine ⟨FreeEdges.matching ?_ table.loopless ⟨0,by decide⟩,
    (table.perfect (by decide +kernel)).mpr (by decide)⟩
  unfold FreeEdges Inc
  simp only [Finset.mem_coe]
  decide +kernel

theorem open_part : G.Augmenting M augment ∧ Whole G ((M : Set E) ∆ N) augment := by
  have h : augment.Trail := by unfold Chain.Trail;decide
  have a : Run (M : Set E) (M : Set E)ᶜ false true augment.edges := by
    simp only [augment,Chain.edges,Run,Set.mem_compl_iff,Finset.mem_coe];decide
  refine ⟨⟨⟨⟨h,by unfold Chain.interior;decide⟩,_,_,a⟩,by decide,?_,?_⟩,h,?_,?_⟩
  · simp only [Unsaturated,Saturated,Inc,Finset.mem_coe];decide +kernel
  · simp only [Unsaturated,Saturated,Inc,Finset.mem_coe];decide +kernel
  · simp only [Set.subset_def,Chain.mem_edgeSupport,Set.mem_symmDiff,Finset.mem_coe];decide +kernel
  simp only [Inc,Set.mem_symmDiff,Finset.mem_coe];decide +kernel

theorem closed_part : square.EvenCycle ∧ G.Alternating M N square ∧
    Whole G ((M : Set E) ∆ N) square := by
  have h : square.Trail := by unfold Chain.Trail;decide
  have a : Run (M : Set E) (N : Set E) true true square.edges := by
    simp only [square,Chain.edges,Run,Finset.mem_coe];decide
  refine ⟨⟨⟨by decide,by decide,h⟩,⟨2,rfl⟩⟩,⟨⟨h,by unfold Chain.interior;decide⟩,_,_,a⟩,h,?_,?_⟩
  · simp only [Set.subset_def,Chain.mem_edgeSupport,Set.mem_symmDiff,Finset.mem_coe];decide +kernel
  simp only [Inc,Set.mem_symmDiff,Finset.mem_coe];decide +kernel

theorem isolated (x : I ⊕ I) :
    (¬G.Saturated ((M : Set E) ∆ N) x) ↔ x = inl 2 ∨ x = inr 0 := by
  revert x
  simp only [Saturated,Inc,Set.mem_symmDiff,Finset.mem_coe]
  decide +kernel

theorem switch : switched M augment = (flipped : Set E) ∧ G.PerfectMatching flipped := by
  have e : switched M augment = (flipped : Set E) := by
    apply Set.ext
    simp only [switched,Chain.mem_edgeSupport,Set.mem_symmDiff,Finset.mem_coe]
    decide +kernel
  obtain ⟨h,a,_⟩ := open_part.1.increase table.loopless original.1.free
  rw [e] at h a
  refine ⟨e,h.perfect_iff.mpr ?_⟩
  rw [a,Set.ncard_coe_finset,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
  decide +kernel

end Xu.Figure513
