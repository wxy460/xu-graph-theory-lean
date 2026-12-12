import XuGraph.Chapter03.PlanarPasting

namespace Xu.UGraph
open Set
variable {V E W F Y I : Type*} {G : UGraph V E} {H : UGraph W F} {K : UGraph Y I}
  {A B S : Set V} {x y : V} {a b : W}

theorem Within.symm {i j : Y} {φ : V → Y} (h : G.Within φ i j) : G.Within φ j i :=
  let ⟨u,v,a,t,r⟩ := h
  ⟨v,u,G.adj_symm a,r,t⟩

theorem Within.apex {i j : Y} {φ : V ↪ Y} (h : G.Within φ i j) :
    G.apex.Within φ.optionMap (some i) (some j) :=
  let ⟨u,v,a,t,r⟩ := h
  ⟨some u,some v,(G.apex_adj _ _).mpr a,congrArg some t,congrArg some r⟩

theorem Within.link (G : UGraph V E) {i : Y} {φ : V ↪ Y} (h : i ∈ range φ) :
    G.apex.Within φ.optionMap none (some i) :=
  let ⟨v,p⟩ := h
  ⟨none,some v,G.apex_link _,rfl,congrArg some p⟩

variable [Finite V] [Finite E] [Finite W] [Finite F] [Finite Y] [Finite I]

theorem Outerplanar.paste (p : G.Outerplanar) (q : H.Outerplanar)
    (φ : V ↪ Y) (ψ : W ↪ Y) (v : ∀ i, i ∈ range φ ∨ i ∈ range ψ)
    (o : (range φ ∩ range ψ).Subsingleton)
    (m : ∀ i t, i ≠ t → K.Adj i t → G.Within φ i t ∨ H.Within ψ i t) : K.Outerplanar := by
  obtain ⟨x,y,d⟩ : ∃ x y, ∀ u w, φ u = ψ w → u = x ∧ w = y := by
    by_cases k : ∃ u w, φ u = ψ w
    · obtain ⟨x,y,l⟩ := k
      refine ⟨x,y,fun u w r => ?_⟩
      have e : φ u = φ x := o ⟨mem_range_self _,w,r.symm⟩ ⟨mem_range_self _,y,l.symm⟩
      exact ⟨φ.injective e,ψ.injective (r.symm.trans (e.trans l))⟩
    exact ⟨G.vertices.some,H.vertices.some,fun u w r => (k ⟨u,w,r⟩).elim⟩
  apply outer_of_apex
  apply p.apex.paste_edge q.apex (.inr (G.apex_link x)) (.inr (H.apex_link y))
    φ.optionMap ψ.optionMap
  · rintro (_|i)
    · exact .inl ⟨none,rfl⟩
    rcases v i with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact .inl ⟨some u,rfl⟩
    exact .inr ⟨some u,rfl⟩
  · rintro (_|u) (_|w) h
    · exact .inl ⟨rfl,rfl⟩
    · contradiction
    · contradiction
    obtain ⟨rfl,rfl⟩ := d u w (Option.some.inj h)
    exact .inr ⟨rfl,rfl⟩
  rintro (_|i) (_|j) n l
  · contradiction
  · exact (v j).imp (Within.link G) (Within.link H)
  · exact (v i).imp (fun c => (Within.link G c).symm) (fun c => (Within.link H c).symm)
  exact (m i j (fun e => n (congrArg some e)) ((K.apex_adj _ _).mp l)).imp Within.apex Within.apex

noncomputable abbrev onVerts (G : UGraph V E) {S : Set V} (h : S.Nonempty) :=
  G.restrict (Subgraph.induced G.Inc S h)

omit [Finite E] [Finite V] in
theorem onVerts_adj (G : UGraph V E) {S : Set V} (h : S.Nonempty) (u v : S) :
    (G.onVerts h).Adj u v ↔ G.Adj u.val v.val :=
  ⟨G.restrict_adj (Subgraph.induced G.Inc S h) u v,
    G.full_adj (Subgraph.induced G.Inc S h) (fun _ a => a) u v⟩

theorem Outerplanar.onSubset {n : S.Nonempty} {a : A.Nonempty}
    (p : (G.onVerts n).Outerplanar) (h : A ⊆ S) : (G.onVerts a).Outerplanar := by
  apply p.of_adj (embeddingOfSubset A S h)
  intro i j _ q
  exact (G.onVerts_adj n _ _).mpr ((G.onVerts_adj a _ _).mp q)

theorem outer_join (n : S.Nonempty) (a : A.Nonempty) (b : B.Nonempty)
    (p : (G.onVerts a).Outerplanar) (q : (G.onVerts b).Outerplanar)
    (k : A ∪ B = S) (o : (A ∩ B).Subsingleton)
    (m : ∀ e, G.inside S e → G.inside A e ∨ G.inside B e) : (G.onVerts n).Outerplanar := by
  subst S
  let f : A ↪ ↥(A ∪ B) := embeddingOfSubset _ _ subset_union_left
  let g : B ↪ ↥(A ∪ B) := embeddingOfSubset _ _ subset_union_right
  apply p.paste q f g
  · rintro ⟨v,h|h⟩
    · exact .inl ⟨⟨v,h⟩,rfl⟩
    exact .inr ⟨⟨v,h⟩,rfl⟩
  · rintro _ ⟨⟨u,rfl⟩,v,i⟩ _ ⟨⟨w,rfl⟩,z,j⟩
    exact Subtype.ext (o (x := u.val) ⟨u.property,(show v.val = u.val from congrArg Subtype.val i) ▸ v.property⟩
      (y := w.val) ⟨w.property,(show z.val = w.val from congrArg Subtype.val j) ▸ z.property⟩)
  intro u v _ h
  have r := (G.onVerts_adj n _ _).mp h
  obtain ⟨e,l⟩ := r
  have t (T : Set V) (i : G.inside T e) : u.val ∈ T ∧ v.val ∈ T :=
    ⟨i _ (by simp [Inc,l]),i _ (by simp [Inc,l])⟩
  have d := m e (by
    intro w j
    rw [Inc,l,Sym2.mem_iff] at j
    exact j.elim (fun c => c.symm ▸ u.property) (fun c => c.symm ▸ v.property))
  rcases d with d|d
  · exact .inl ⟨⟨_,(t A d).1⟩,⟨_,(t A d).2⟩,(G.onVerts_adj a _ _).mpr ⟨e,l⟩,rfl,rfl⟩
  exact .inr ⟨⟨_,(t B d).1⟩,⟨_,(t B d).2⟩,(G.onVerts_adj b _ _).mpr ⟨e,l⟩,rfl,rfl⟩

theorem outer_on_robust (n : S.Nonempty)
    (p : ∀ T ⊆ S, ∀ h : G.Robust T, (G.onVerts h.1).Outerplanar) : (G.onVerts n).Outerplanar := by
  induction S using WellFounded.induction (measure (fun T : Set V => T.ncard)).wf with
  | h S ih =>
    by_cases r : G.Robust S
    · exact p S Subset.rfl r
    obtain ⟨A,B,a,b,l,t,u,m,q⟩ := (em (G.Joined S)).elim
      (fun h => separate_at_cut h n r) (fun h => separate_pieces h)
    have x := ih A (ncard_lt_ncard l) a (fun T g => p T (g.trans l.1))
    have y := ih B (ncard_lt_ncard t) b (fun T g => p T (g.trans t.1))
    exact outer_join n a b x y u m q

theorem outer_of_robust
    (p : ∀ T, ∀ h : G.Robust T, (G.onVerts h.1).Outerplanar) : G.Outerplanar := by
  have t := outer_on_robust (G := G) (S := univ) ⟨G.vertices.some,trivial⟩ (fun T _ => p T)
  exact t.of_adj (Equiv.Set.univ V).symm.toEmbedding (fun _ _ _ a => (G.onVerts_adj _ _ _).mpr a)

theorem outer_iff_blocks (G : UGraph V E) :
    G.Outerplanar ↔ ∀ H : Subgraph G.Inc, G.IsBlock H → (G.restrict H).Outerplanar := by
  refine ⟨fun p H _ => p.restrict H,fun k => outer_of_robust ?_⟩
  intro S r
  let C : Set (Set V) := {T | S ⊆ T ∧ G.Robust T}
  obtain ⟨T,⟨s,t⟩,m⟩ := (Set.toFinite C).exists_maximal ⟨S,Subset.rfl,r⟩
  let H := Subgraph.induced G.Inc T t.1
  have a : G.Full H := fun _ b => b
  have b : G.IsBlock H := (G.isBlock_iff _).mpr
    ⟨a,subset_univ _,t,fun _ _ g l => m ⟨s.trans l,g⟩ l⟩
  exact Outerplanar.onSubset (G := G) (n := t.1) (k H b) s

end Xu.UGraph
