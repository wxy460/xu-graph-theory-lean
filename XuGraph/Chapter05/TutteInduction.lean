import XuGraph.Chapter05.ResidualTutte

namespace Xu.UGraph
open Set
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {U : Set V}

theorem Barrier.assemble [Finite V] (b : G.Barrier U)
    (a : ∀ C, G.PartAfter U C → ∀ x ∈ C, G.Pairable (C \ {x})) :
    G.Pairable univ := by
  obtain ⟨f,j,r,t⟩ := b.attach
  have u (C) : f C ∈ U := r ▸ mem_range_self C
  apply pair_family (fun C : G.oddParts U => insert (f C) C.val)
  · intro C
    obtain ⟨x,m,w⟩ := t C
    have k := a _ C.property.1 x m
    have d : Disjoint {f C,x} (C.val \ {x}) := by
      rw [disjoint_left]
      rintro _ i p
      rcases i with h|h
      · exact C.property.1.outside _ p.1 (h.symm ▸ u C)
      exact p.2 h
    rw [show insert (f C) C.val = {f C,x} ∪ (C.val \ {x}) by ext; simp; grind]
    exact (pair_adj w).union k d
  · intro x
    by_cases m : x ∈ U
    · obtain ⟨C,h⟩ := (show x ∈ range f by rwa [r])
      exact ⟨C,.inl h.symm⟩
    obtain ⟨C,p,i⟩ := G.has_part m
    exact ⟨⟨C,p,b.odd p⟩,.inr i⟩
  rintro C R x (h|h) (k|k)
  · exact j (h.symm.trans k)
  · exact (R.property.1.outside _ k (h.symm ▸ u C)).elim
  · exact (C.property.1.outside _ h (k.symm ▸ u R)).elim
  exact Subtype.ext (C.property.1.same R.property.1 h k)

theorem pair_by_order (n : ℕ) :
    ∀ {W : Type u} {F : Type v} [Finite W] (D : UGraph W F),
      Nat.card W = n → D.TutteCondition → D.Pairable univ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W F inst D eq h
    obtain ⟨U,b⟩ := h.barrier
    apply b.assemble
    intro C c x i
    rcases (C \ {x}).eq_empty_or_nonempty with r|r
    · rw [r]
      exact D.pair_empty
    let H := Subgraph.induced D.Inc (C \ {x}) r
    have m : Nat.card H.verts < n := by
      change Nat.card (C \ {x} : Set W) < n
      rw [Nat.card_coe_set_eq,← eq,← ncard_univ]
      exact ncard_lt_ncard (show C \ {x} ⊂ univ from
        ⟨subset_univ _,fun e => (e (mem_univ x)).2 rfl⟩)
    exact (ih _ m (D.restrict H) rfl (b.critical c i r)).lift

theorem PerfectMatching.crosses_odd {M : Set E} (m : G.PerfectMatching M)
    {C : Set V} (k : Odd C.ncard) : ∃ e ∈ M, ∃ x ∈ C, ∃ y ∉ C, G.ends e = s(x,y) := by
  by_contra! n
  let N := {e | e ∈ M ∧ ∃ x ∈ C, G.Inc e x}
  have a : G.FreeEdges N := m.1.free.subset (fun _ i => i.1)
  have r : G.matchedPoints N = C := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨e,⟨v,x,i,j⟩,h⟩
      obtain ⟨z,w⟩ := Sym2.mem_iff_exists.mp j
      rw [Inc,w,Sym2.mem_iff] at h
      rcases h with rfl|rfl
      · exact i
      exact not_not.mp (fun l => n e v x i y l w)
    intro x i
    obtain ⟨e,v,j⟩ := m.2 x trivial
    exact ⟨e,⟨v,x,i,j⟩,j⟩
  have q := a.count m.1.1
  rw [r] at q
  obtain ⟨i,t⟩ := k
  omega

variable [Finite V]

theorem PerfectMatching.odd_to_set {M : Set E} (m : G.PerfectMatching M) :
    G.TutteCondition := by
  intro S
  choose e w x i y j t using fun c : G.oddParts S => m.crosses_odd c.property.2
  have k (c) : y c ∈ S := by
    by_contra f
    exact j c (c.property.1.closed _ (i c) _ f ⟨_,t c⟩)
  have p : Function.Injective y := by
    intro c d h
    have a := m.1.free (w c) (w d) (x := y c)
      (by simp [Inc,t]) (by simp [Inc,h,t])
    have b := (t c).symm.trans ((congrArg G.ends a).trans (t d))
    rw [h,Sym2.eq_iff] at b
    have u : x c = x d := b.elim And.left (fun r => r.1.trans r.2)
    exact Subtype.ext (c.property.1.same d.property.1 (u ▸ i c) (i d))
  rw [G.odd_count_eq,← Nat.card_coe_set_eq,← ncard_range_of_injective p]
  exact ncard_le_ncard (range_subset_iff.mpr k)

theorem Barrier.after_one (b : G.Barrier U) {C : Set V} (c : G.PartAfter U C)
    {x : V} (i : x ∈ C) : G.Pairable (C \ {x}) := by
  rcases (C \ {x}).eq_empty_or_nonempty with r|r
  · rw [r]
    exact G.pair_empty
  exact (pair_by_order _ _ rfl (b.critical c i r)).lift

theorem tutte_induction (l : G.Loopless) :
    (∃ M, G.PerfectMatching M) ↔ G.TutteCondition :=
  ⟨by rintro ⟨_,m⟩;exact m.odd_to_set,fun t => (pair_by_order _ G rfl t).perfect l⟩

end
end Xu.UGraph
