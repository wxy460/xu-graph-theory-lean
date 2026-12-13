import XuGraph.Chapter05.OddComponents
import XuGraph.Chapter05.HallOn

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {U C T R : Set V}

structure Barrier (G : UGraph V E) (U : Set V) : Prop where
  ok : G.TutteCondition
  nonempty : U.Nonempty
  tight : G.oddCount U = U.ncard
  largest : ∀ W : Set V, G.oddCount W = W.ncard → W.ncard ≤ U.ncard

theorem PartAfter.stays (c : G.PartAfter U C) (m : U ⊆ T)
    (k : ∀ x ∈ C, x ∉ T) : G.PartAfter T C :=
  ⟨c.ne,k,c.linked,fun x a y u h => c.closed x a y (fun w => u (m w)) h⟩

theorem PartAfter.inside (c : G.PartAfter U C) (p : G.PartAfter (Cᶜ ∪ T) R) :
    R ⊆ C ∧ G.PartAfter (U ∪ T) R := by
  have b : R ⊆ C := fun x a => not_not.mp fun w => p.outside x a (.inl w)
  refine ⟨b,p.ne,fun x a u => u.elim (c.outside _ (b a)) (fun z => p.outside _ a (.inr z)),
    p.linked,?_⟩
  intro x i y j h
  have m := c.closed _ (b i) y (fun t => j (.inl t)) h
  exact p.closed x i y (fun r => r.elim (fun k => k m) (fun w => j (.inr w))) h

theorem PartAfter.others (c : G.PartAfter U C) (t : T ⊆ C) :
    G.oddParts U \ {C} ⊆ G.oddParts (U ∪ T) := by
  rintro R ⟨⟨p,k⟩,n⟩
  refine ⟨p.stays subset_union_left ?_,k⟩
  exact fun x i h => h.elim (p.outside _ i) (fun y => n (p.same c i (t y)))

variable [Finite V]

theorem TutteCondition.even (h : G.TutteCondition) : Even (Nat.card V) := by
  have a := h ∅
  have p := G.odd_parity ∅
  simp only [ncard_empty,Nat.odd_iff,Nat.sub_zero] at a p
  rw [Nat.even_iff]
  omega

theorem TutteCondition.single (h : G.TutteCondition) (x : V) :
    G.oddCount {x} = 1 := by
  have a := h {x}
  have p := G.odd_parity {x}
  simp only [ncard_singleton,Nat.odd_iff] at a p
  obtain ⟨m,l⟩ := h.even
  haveI := G.vertices
  have e := Nat.card_pos (α := V)
  omega

theorem TutteCondition.barrier (h : G.TutteCondition) : ∃ U, G.Barrier U := by
  obtain ⟨x⟩ := G.vertices
  have s := (h.single x).trans (ncard_singleton x).symm
  obtain ⟨U,m,k⟩ := (Set.toFinite {U : Set V | G.oddCount U = U.ncard}).exists_maximalFor
    Set.ncard _ ⟨{x},s⟩
  have u (W : Set V) (p : G.oddCount W = W.ncard) : W.ncard ≤ U.ncard :=
    le_of_not_gt fun w => w.not_ge (k p w.le)
  have j := u _ s
  rw [ncard_singleton] at j
  exact ⟨U,h,(ncard_pos (Set.toFinite _)).mp j,m,u⟩

theorem Barrier.drop (b : G.Barrier U) (t : T ⊆ C) (a : T.Nonempty)
    (c : G.PartAfter U C) : G.oddCount (U ∪ T) + 2 ≤ U.ncard + T.ncard := by
  have e := ncard_union_eq (s := U) (t := T)
    (disjoint_left.mpr fun _ i j => c.outside _ (t j) i)
  have p := b.ok (U ∪ T)
  have h := G.odd_parity (U ∪ T)
  have g := ncard_le_ncard (subset_univ (U ∪ T))
  rw [ncard_univ] at g
  have n := b.largest (U ∪ T)
  have u := (ncard_pos (Set.toFinite _)).mpr a
  obtain ⟨m,l⟩ := b.ok.even
  simp only [Nat.odd_iff] at h
  omega

theorem Barrier.odd (b : G.Barrier U) (c : G.PartAfter U C) : Odd C.ncard := by
  by_contra n
  obtain ⟨x,t⟩ := c.ne
  have u := b.drop (singleton_subset_iff.mpr t) (singleton_nonempty _) c
  rw [ncard_singleton,G.odd_count_eq] at u
  have j : G.oddParts U ⊆ G.oddParts (U ∪ {x}) :=
    fun P i => c.others (singleton_subset_iff.mpr t)
      ⟨i,fun a => n ((mem_singleton_iff.mp a : P = C) ▸ i.2)⟩
  have v := ncard_le_ncard j
  rw [← G.odd_count_eq,b.tight] at v
  omega

theorem Barrier.residual (b : G.Barrier U) (c : G.PartAfter U C)
    (t : T ⊆ C) (a : T.Nonempty) : G.oddCount (Cᶜ ∪ T) + 1 ≤ T.ncard := by
  have s : G.oddParts (Cᶜ ∪ T) ⊆ G.oddParts (U ∪ T) :=
    fun _ i => ⟨(c.inside i.1).2,i.2⟩
  have d : Disjoint (G.oddParts U \ {C}) (G.oddParts (Cᶜ ∪ T)) := by
    refine disjoint_left.mpr fun P w i => ?_
    obtain ⟨x,h⟩ := i.1.ne
    exact w.2 (w.1.1.same c h ((c.inside i.1).1 h))
  have r := ncard_le_ncard (union_subset (c.others t) s)
  have z : C ∈ G.oddParts U := ⟨c,b.odd c⟩
  rw [ncard_union_eq d,ncard_diff_singleton_of_mem z,← G.odd_count_eq,
    ← G.odd_count_eq,← G.odd_count_eq,b.tight] at r
  have k := b.drop t a c
  omega

end
end Xu.UGraph
