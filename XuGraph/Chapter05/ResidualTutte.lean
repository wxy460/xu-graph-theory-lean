import XuGraph.Chapter05.MatchingOn

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {U C : Set V} {x : V}
variable {H : Subgraph G.Inc}

theorem Full.part (h : G.Full H) {A B : Set H.verts}
    (p : (G.restrict H).PartAfter A B) :
    G.PartAfter (H.vertsᶜ ∪ Subtype.val '' A) (Subtype.val '' B) := by
  refine ⟨p.ne.image _,?_,?_,?_⟩
  · rintro _ ⟨v,i,rfl⟩ (t|t)
    · exact t v.property
    exact p.outside _ i (Subtype.val_injective.mem_set_image.mp t)
  · rintro P s _ ⟨v,i,rfl⟩ _ ⟨w,j,rfl⟩ u
    exact p.linked (P ∘ Subtype.val)
      (fun _ m _ n d => s _ ⟨_,m,rfl⟩ _ ⟨_,n,rfl⟩ (G.restrict_adj H _ _ d)) _ i _ j u
  rintro _ ⟨v,i,rfl⟩ y l a
  have r : y ∈ H.verts := not_not.mp fun u => l (.inl u)
  let z : H.verts := ⟨y,r⟩
  have u : z ∉ A := fun t => l (.inr ⟨_,t,rfl⟩)
  exact ⟨z,p.closed v i z u (G.full_adj H h v z a),rfl⟩

theorem Full.odd_bound [Finite V] (h : G.Full H) (A : Set H.verts) :
    (G.restrict H).oddCount A ≤ G.oddCount (H.vertsᶜ ∪ Subtype.val '' A) := by
  rw [odd_count_eq,odd_count_eq]
  have j := image_injective.mpr (Subtype.val_injective (p := (· ∈ H.verts)))
  rw [← j.injOn.ncard_image (s := (G.restrict H).oddParts A)]
  refine ncard_le_ncard ?_
  rintro _ ⟨B,⟨p,m⟩,rfl⟩
  exact ⟨h.part p,by rw [Subtype.val_injective.injOn.ncard_image];exact m⟩

theorem Barrier.critical [Finite V] (b : G.Barrier U) (c : G.PartAfter U C) (i : x ∈ C)
    (j : (C \ {x}).Nonempty) :
    (G.restrict (Subgraph.induced G.Inc (C \ {x}) j)).TutteCondition := by
  intro A
  have h : G.Full (Subgraph.induced G.Inc (C \ {x}) j) := fun _ a => a
  apply (h.odd_bound A).trans
  let T : Set V := Subtype.val '' A
  change G.oddCount ((C \ {x})ᶜ ∪ T) ≤ A.ncard
  have m : T ⊆ C \ {x} := image_subset_iff.mpr fun v _ => v.property
  have r := b.residual c (insert_subset i (m.trans diff_subset)) (insert_nonempty x T)
  have u : x ∉ T := fun a => (m a).2 rfl
  rw [ncard_insert_of_notMem u,show T.ncard = A.ncard from Subtype.val_injective.injOn.ncard_image] at r
  rw [show (C \ {x})ᶜ ∪ T = Cᶜ ∪ insert x T by ext; simp; tauto]
  exact Nat.le_of_succ_le_succ r

theorem Barrier.hall [Finite V] (b : G.Barrier U)
    (A : Set (Set V)) (s : A ⊆ G.oddParts U) :
    A.ncard ≤ {v | ∃ C ∈ A, v ∈ U ∧ ∃ x ∈ C, G.Adj v x}.ncard := by
  let R := {v | ∃ C ∈ A, v ∈ U ∧ ∃ x ∈ C, G.Adj v x}
  apply le_trans _ (b.ok R)
  rw [odd_count_eq]
  refine ncard_le_ncard ?_
  intro C i
  obtain ⟨c,k⟩ := s i
  refine ⟨⟨c.ne,?_,c.linked,?_⟩,k⟩
  · rintro x m ⟨_,_,t,_⟩
    exact c.outside x m t
  intro x m y j a
  exact c.closed _ m y (fun u => j ⟨C,i,u,x,m,G.adj_symm a⟩) a

theorem Barrier.attach [Finite V] (b : G.Barrier U) :
    ∃ f : G.oddParts U → V, Function.Injective f ∧ range f = U ∧
      ∀ C : G.oddParts U, ∃ x ∈ C.val, G.Adj (f C) x := by
  obtain ⟨f,j,a⟩ := hall_on (G.oddParts U)
    (fun C v => v ∈ U ∧ ∃ x ∈ C, G.Adj v x) b.hall
  refine ⟨f,j,eq_of_subset_of_ncard_le (range_subset_iff.mpr fun i => (a i).1) ?_,
    fun i => (a i).2⟩
  rw [ncard_range_of_injective j,Nat.card_coe_set_eq,← G.odd_count_eq,b.tight]

end
end Xu.UGraph
