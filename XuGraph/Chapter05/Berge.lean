import XuGraph.Chapter05.Defect

namespace Xu.UGraph
open Set Sum
noncomputable section
variable {V E U : Type*} {G : UGraph V E} {M : Set E} {S : Set V}
  {P : Set (E ⊕ NewEdges V U)}

theorem FreeEdges.old (a : (G.enlarge U).FreeEdges P) :
    G.FreeEdges (inl ⁻¹' P) :=
  fun _ h _ k _ i j => Sum.inl.inj (a h k ((G.old_inc _ _).mpr i) ((G.old_inc _ _).mpr j))

theorem FreeEdges.loss [Finite U] (a : (G.enlarge U).FreeEdges P) :
    P.ncard ≤ (inl ⁻¹' P : Set E).ncard + Nat.card U := by
  let W : Set (NewEdges V U) := inr ⁻¹' P
  have q : InjOn (fun p : NewEdges V U => p.val.2) W := by
    intro p i r j b
    refine Sum.inr.inj (a i j (x := inr p.val.2) ?_ ?_)
    · simp [Inc,enlarge]
    simp [Inc,enlarge,b]
  have c : W.ncard ≤ Nat.card U := by
    rw [← q.ncard_image]
    exact ncard_le_card _
  have h : P = inl '' (inl ⁻¹' P) ∪ inr '' W := by
    refine Subset.antisymm ?_ (union_subset (image_preimage_subset _ _) (image_preimage_subset _ _))
    rintro (e|p) i
    · exact .inl ⟨_,i,rfl⟩
    exact .inr ⟨_,i,rfl⟩
  calc
    _ ≤ (inl '' (inl ⁻¹' P) : Set (E ⊕ NewEdges V U)).ncard + (inr '' W : Set (E ⊕ NewEdges V U)).ncard := by
      exact (congrArg Set.ncard h).trans_le (ncard_union_le _ _)
    _ ≤ _ := by
      rw [Sum.inl_injective.injOn.ncard_image,Sum.inr_injective.injOn.ncard_image]
      exact Nat.add_le_add_left c _

variable [Finite V] [Finite E]

omit [Finite V] in
theorem MaximumMatching.dominates (m : G.MaximumMatching M) {N} (n : G.FreeEdges N) :
    N.ncard ≤ M.ncard := by
  rcases N.eq_empty_or_nonempty with rfl|k
  · simp
  exact m.2 _ (n.matching m.1.1 k)

theorem MaximumMatching.lower (m : G.MaximumMatching M) {d : ℕ}
    (p : Even (Nat.card V + d)) (b : ∀ S : Set V, G.oddCount S ≤ S.ncard + d) :
    Nat.card V - 2*M.ncard ≤ d := by
  have t : Even (Nat.card V + Nat.card (Fin d)) := by rw [Nat.card_fin];exact p
  obtain ⟨P,g⟩ := (enlarged_perfect m.1.1 t).mpr (by rw [Nat.card_fin];exact b)
  have k := m.dominates g.1.free.old
  have l := g.1.free.loss
  have h := g.count
  rw [Nat.card_sum,Nat.card_fin] at h
  rw [Nat.card_fin] at l
  omega

theorem MaximumMatching.tight (m : G.MaximumMatching M) :
    ∃ S : Set V, G.oddCount S + 2*M.ncard = S.ncard + Nat.card V := by
  let d := Nat.card V - 2*M.ncard
  have bound := m.1.bound
  by_contra! w
  have strict (S : Set V) : G.oddCount S + 2 ≤ S.ncard + d := by
    have b := m.1.defect S
    have t := w S
    have l := ncard_le_card S
    have e := G.odd_parity S
    simp only [Nat.odd_iff] at e
    unfold d
    omega
  have two : 2 ≤ d := by
    have b := strict ∅
    rw [ncard_empty] at b
    omega
  have p : Even (Nat.card V + (d-2)) := ⟨Nat.card V - M.ncard - 1,by unfold d at *;omega⟩
  have low := m.lower p (fun S => by have := strict S;omega)
  omega

theorem berge (m : G.MaximumMatching M) :
    IsGreatest {r | ∃ S : Set V, G.oddCount S - S.ncard = r} (Nat.card V - 2*M.ncard) := by
  obtain ⟨S,h⟩ := m.tight
  refine ⟨⟨S,by omega⟩,?_⟩
  rintro _ ⟨T,rfl⟩
  have u := m.1.defect T
  omega

theorem berge_formula (m : G.MaximumMatching M) :
    M.ncard = (Nat.card V - sSup {r | ∃ S : Set V, G.oddCount S - S.ncard = r}) / 2 := by
  rw [(berge m).csSup_eq]
  have h := m.1.bound
  omega

end
end Xu.UGraph
