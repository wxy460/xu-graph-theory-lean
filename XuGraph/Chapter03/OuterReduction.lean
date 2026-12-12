import XuGraph.Chapter03.OuterEar

namespace Xu.UGraph
open Set
universe u v
variable {V : Type u} {E : Type v} {W F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V}

theorem NoOuterMinor.descend (q : G.NoOuterMinor) (m : H.MinorOf G) : H.NoOuterMinor :=
  ⟨fun k => q.1 (MinorOf.trans k m),fun k => q.2 (MinorOf.trans k m)⟩

theorem MinorOf.of_adj (s : H.Simple) (φ : W ↪ V)
    (h : ∀ u v, H.Adj u v → G.Adj (φ u) (φ v)) : H.MinorOf G := by
  obtain ⟨j,k⟩ := preserves_of_adj s φ h
  exact .sub k

theorem NoOuterMinor.low [Fintype V] [Fintype E] [DecidableEq V] (q : G.NoOuterMinor)
    (s : G.Simple) (n : 4 ≤ G.order) :
    ∃ a b, a ≠ b ∧ ¬G.Adj a b ∧ G.degree a ≤ 2 ∧ G.degree b ≤ 2 := by
  let S := range (@some V)
  have t : 4 ≤ S.ncard := by
    dsimp only [S]
    rw [ncard_range_of_injective (fun _ _ h => Option.some.inj h),Nat.card_eq_fintype_card]
    exact n
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,m,l,r,u⟩ := ((no_outer_minor_iff _).mp q).two_low
    (apex_simple s) (x := none) (S := S) (by simp [S]) (by rintro _ ⟨v,rfl⟩; exact G.apex_link v) t
  have d (x : V) : {v ∈ S | G.apex.Adj (some x) v}.ncard = G.degree x := by
    have e : {v ∈ S | G.apex.Adj (some x) v} = some '' {v | G.Adj x v} := by
      ext v
      cases v <;> simp [S,apex_adj]
    rw [e,ncard_image_of_injective _ (fun _ _ h => Option.some.inj h),neighbor_count s]
  rw [d] at r u
  exact ⟨a,b,fun e => m (congrArg some e),fun g => l ((G.apex_adj _ _).mpr g),r,u⟩

theorem Robust.second_neighbor [Fintype V] (h : G.Robust univ) (n : 3 ≤ G.order)
    (d : x ≠ y) : ∃ w, w ≠ y ∧ G.Adj x w := by
  obtain ⟨v,r⟩ : ∃ v, v ∉ ({x,y} : Set V) := by
    by_contra! k
    have q := ncard_le_ncard (show univ ⊆ ({x,y} : Set V) from fun z _ => k z)
    rw [ncard_univ,Nat.card_eq_fintype_card,ncard_pair d] at q
    unfold order at n
    omega
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at r
  obtain ⟨w,j,_,a⟩ := (h.2.2 y).neighbor (x := x) (y := v) ⟨trivial,d⟩ ⟨trivial,r.2⟩ (Ne.symm r.1)
  exact ⟨w,j.2,a⟩

theorem Robust.low_pair [Fintype V] [Fintype E] [DecidableEq V] (h : G.Robust univ)
    (n : 3 ≤ G.order) (s : G.Simple) (d : G.degree x ≤ 2) :
    ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ ∀ u, G.Adj x u → u = y ∨ u = z := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < G.order by omega)
  obtain ⟨v,l⟩ := exists_ne x
  obtain ⟨y,_,m,a⟩ := h.2.1.neighbor (x := x) (y := v) trivial trivial l.symm
  obtain ⟨z,b,f⟩ := two_neighbors_cover s a (by omega)
  obtain ⟨w,k,t⟩ := h.second_neighbor n m.symm
  exact ⟨y,z,fun e => k (((f w t).resolve_left k).trans e.symm),a,b,f⟩

theorem smooth_minor (G : UGraph V E) (x : V) (n : ∃ v, v ≠ x) (a b : {w // w ≠ x})
    (p : G.Adj x a.val) (q : G.Adj x b.val) (s : (G.smooth x n a b).Simple) :
    (G.smooth x n a b).MinorOf G := by
  obtain ⟨e,d⟩ := G.adj_symm p
  refine .contract a.property d (MinorOf.of_adj s (Function.Embedding.refl _) ?_)
  intro i j h
  have m := distinct_adj s h
  apply (contract_distinct a.property d m).mpr
  obtain ⟨_|f,r⟩ := h
  · rcases Sym2.eq_iff.mp (show s(a,b) = s(i,j) from r) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,q⟩)
    exact .inr (.inr ⟨rfl,q⟩)
  exact .inl ((G.drop_adj x n i j).mp ⟨f,r⟩)

theorem outer_robust_step [Fintype V] [Fintype E] (h : G.Robust univ)
    (n : 4 ≤ G.order) (s : G.Simple) (q : G.NoOuterMinor)
    (ih : ∀ {W : Type u} {F : Type v} (L : UGraph W F) [Fintype W] [Fintype F],
      L.order < G.order → L.Simple → L.NoOuterMinor → L.Outerplanar) : G.Outerplanar := by
  classical
  obtain ⟨x,_,_,_,l,_⟩ := q.low s n
  obtain ⟨y,z,i,a,b,f⟩ := h.low_pair (by omega) s l
  have k := q.remaining h s i a b f
  let u : {v // v ≠ x} := ⟨y,(distinct_adj s a).symm⟩
  let w : {v // v ≠ x} := ⟨z,(distinct_adj s b).symm⟩
  have non : ∃ v, v ≠ x := ⟨y,u.property⟩
  letI := Fintype.ofFinite (G.offVertex x non).verts
  letI := Fintype.ofFinite (G.offVertex x non).edges
  have size : (G.dropVertex x non).order < G.order :=
    Fintype.card_subtype_lt (p := (· ∈ (G.offVertex x non).verts)) (x := x) (fun j => j rfl)
  have t := restrict_simple s (G.offVertex x non)
  by_cases e : (G.dropVertex x non).Adj u w
  · exact outer_add_back t e k (fun _ _ => (G.drop_adj x non _ _).mpr) f
      (ih (G.dropVertex x non) size t (q.descend (.restrict _ _)))
  have r : (G.smooth x non u w).Simple := add_simple t (fun d => i (congrArg Subtype.val d)) e
  have m := G.smooth_minor x non u w a b r
  exact outer_add_back r (y := u) (z := w) ⟨none,rfl⟩ k
    (fun _ _ a => keeps_adj ((G.drop_adj x non _ _).mpr a)) f
    (ih (G.smooth x non u w) size r (q.descend m))

end Xu.UGraph
