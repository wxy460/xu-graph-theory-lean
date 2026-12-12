import XuGraph.Chapter02.TreeCounts

namespace Xu.UGraph
open Finset
open scoped symmDiff
variable {V E W : Type*} (G : UGraph V E) {F T : Finset E} {a b : E} {S : Set V}

theorem exchange_separator (t : G.SpanningTree T) (ca : a ∈ G.cut S) :
    ∃ b ∈ T, b ∈ G.cut S ∧ ∃ U, a ∈ G.cut U ∧ ∀ e ∈ T, e ∈ G.cut U ↔ e = b := by
  classical
  let C (U : Set V) := T.filter fun e => e ∈ G.cut U
  suffices ∀ n : ℕ, ∀ U, a ∈ G.cut U → C U ⊆ C S → (C U).card = n →
      ∃ b ∈ T, b ∈ G.cut S ∧ ∃ B, a ∈ G.cut B ∧ ∀ e ∈ T, e ∈ G.cut B ↔ e = b from
    this _ S ca (Subset.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U cu sub sz
    obtain ⟨x,m,y,r,l⟩ := cu
    obtain ⟨e,v⟩ := (G.onEdges T).connected_iff_cut.mp t.1 U ⟨x,m⟩ ⟨y,r⟩
    have me : e.val ∈ C U := mem_filter.mpr ⟨e.property,v⟩
    obtain ⟨B,z⟩ := G.forest_on_iff.mp t.2 _ e.property
    by_cases h : a ∈ G.cut B
    · exact ⟨e,e.property,(mem_filter.mp (sub me)).2,B,h,z⟩
    have lt : C (U ∆ B) ⊂ C U := by
      constructor
      · intro f w
        obtain ⟨q,s⟩ := mem_filter.mp w
        rw [G.cut_symmDiff,Set.mem_symmDiff,z f q] at s
        refine mem_filter.mpr ⟨q,?_⟩
        rcases s with u|⟨rfl,l⟩
        · exact u.1
        exact (l v).elim
      intro back
      have l := (mem_filter.mp (back me)).2
      rw [G.cut_symmDiff,Set.mem_symmDiff,z _ e.property] at l
      exact l.elim (fun u => u.2 rfl) (fun u => u.2 v)
    apply ih _ ((card_lt_card lt).trans_eq sz) _ _ (Subset.trans lt.1 sub) rfl
    rw [G.cut_symmDiff,Set.mem_symmDiff]
    exact Or.inl ⟨⟨x,m,y,r,l⟩,h⟩

variable [Fintype V] [DecidableEq E]

theorem exchange_cut (t : G.SpanningTree T) (out : a ∉ T) (ca : a ∈ G.cut S) :
    ∃ b ∈ T, b ∈ G.cut S ∧ G.SpanningTree (insert a (T.erase b)) := by
  obtain ⟨b,m,v,B,c,h⟩ := G.exchange_separator t ca
  refine ⟨b,m,v,G.tree_of_forest_size (G.forest_insert (G.forest_mono t.2 (erase_subset b T))
    (S := B) ?_ c) ?_⟩
  · intro e q r
    exact (mem_erase.mp q).1 ((h _ (mem_of_mem_erase q)).mp r)
  rw [card_insert_of_notMem (fun l => out (mem_of_mem_erase l)),card_erase_add_one m]
  exact G.spanning_tree_size t

variable [AddCommMonoid W] [LinearOrder W] (w : E → W)

def MinimumTree (T : Finset E) :=
  G.SpanningTree T ∧ ∀ H, G.SpanningTree H → T.sum w ≤ H.sum w

def MaximumTree (T : Finset E) :=
  G.SpanningTree T ∧ ∀ H, G.SpanningTree H → H.sum w ≤ T.sum w

def MinimumConnection := ∃ T, G.MinimumTree w T

def Extendible (F : Finset E) := ∃ T, G.MinimumTree w T ∧ F ⊆ T

def Light (S : Set V) (a : E) := a ∈ G.cut S ∧ ∀ b ∈ G.cut S, w a ≤ w b

def SafeStep (F : Finset E) (a : E) :=
  ∃ S, (∀ b ∈ F, b ∉ G.cut S) ∧ G.Light w S a

omit [Fintype V] [DecidableEq E] in
theorem minimum_iff [Fintype E] : G.MinimumConnection w ↔ G.Connected := by
  constructor
  · rintro ⟨T,h,_⟩
    exact G.spanning_tree_iff.mp ⟨T,h⟩
  intro c
  obtain ⟨T,m,z⟩ := exists_min_image G.spanningTrees (fun T => T.sum w)
    (card_pos.mp (G.treeCount_pos.mpr c))
  exact ⟨T,G.trees_mem.mp m,fun _ t => z _ (G.trees_mem.mpr t)⟩

omit [DecidableEq E] in
theorem unit_minimum (h : G.SpanningTree T) : G.MinimumTree (fun _ => (1 : ℕ)) T := by
  refine ⟨h,fun H t => ?_⟩
  have eq := Nat.add_right_cancel ((G.spanning_tree_size h).trans (G.spanning_tree_size t).symm)
  simp [eq]

omit [Fintype V] [LinearOrder W] in
theorem exchange_weight (out : a ∉ T) (m : b ∈ T) :
    (insert a (T.erase b)).sum w + w b = T.sum w + w a := by
  rw [sum_insert (fun l => out (mem_of_mem_erase l)),add_assoc,sum_erase_add _ _ m,add_comm]

variable [IsOrderedCancelAddMonoid W]

theorem minimum_exchange (h : G.MinimumTree w T) (sub : F ⊆ T) (step : G.SafeStep w F a) :
    ∃ H, G.MinimumTree w H ∧ insert a F ⊆ H ∧ (Function.Injective w → H = T) := by
  by_cases m : a ∈ T
  · exact ⟨T,h,insert_subset m sub,fun _ => rfl⟩
  obtain ⟨U,miss,c⟩ := step
  obtain ⟨b,t,z,k⟩ := G.exchange_cut h.1 m c.1
  have s : F ⊆ T.erase b :=
    fun e u => mem_erase.mpr ⟨fun r => miss e u (r.symm ▸ z),sub u⟩
  have r := exchange_weight w m t
  have v := c.2 _ z
  have le : (insert a (T.erase b)).sum w ≤ T.sum w := by
    apply (add_le_add_iff_right (w b)).mp
    rw [r]
    exact add_le_add_right v _
  refine ⟨_,⟨k,fun H j => le.trans (h.2 H j)⟩,insert_subset_insert a s,fun inj => ?_⟩
  have eq : w a = w b := by
    apply add_left_cancel (a := T.sum w)
    rw [← r,h.2 _ k |>.antisymm le]
  exact (m ((inj eq).symm ▸ t)).elim

theorem extend_light (h : G.Extendible w F) (step : G.SafeStep w F a) :
    G.Extendible w (insert a F) := by
  obtain ⟨_,t,s⟩ := h
  obtain ⟨H,c,r,_⟩ := G.minimum_exchange w t s step
  exact ⟨H,c,r⟩

omit [IsOrderedCancelAddMonoid W] [DecidableEq E] in
theorem extendible_full (h : G.Extendible w F) (size : F.card + 1 = G.order) :
    G.MinimumTree w F := by
  obtain ⟨T,t,s⟩ := h
  rwa [eq_of_subset_of_card_le s (Nat.add_right_cancel
    ((G.spanning_tree_size t.1).trans size.symm)).le]

end Xu.UGraph
