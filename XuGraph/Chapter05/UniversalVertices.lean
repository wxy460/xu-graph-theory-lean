import XuGraph.Chapter05.OddComponents

namespace Xu.UGraph
open Set Sum
noncomputable section

variable {V E U : Type*} (G : UGraph V E)
abbrev NewEdges (V U : Type*) := {p : (V ⊕ U) × U // p.1 ≠ inr p.2}

def enlarge (U : Type*) : UGraph (V ⊕ U) (E ⊕ NewEdges V U) where
  vertices := G.vertices.map inl
  ends
    | inl e => (G.ends e).map inl
    | inr p => s(p.val.1,inr p.val.2)

theorem old_inc (e : E) (x : V) : (G.enlarge U).Inc (inl e) (inl x) ↔ G.Inc e x := by
  obtain ⟨⟨a,b⟩,h⟩ := Sym2.mk_surjective (G.ends e)
  change s(a,b) = G.ends e at h
  simp [Inc,enlarge,← h]

theorem new_not_inc (e : E) (u : U) : ¬ (G.enlarge U).Inc (inl e) (inr u) := by
  obtain ⟨⟨a,b⟩,h⟩ := Sym2.mk_surjective (G.ends e)
  change s(a,b) = G.ends e at h
  simp [Inc,enlarge,← h]

theorem old_adj (x y : V) : (G.enlarge U).Adj (inl x) (inl y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨e|p,h⟩
    · refine ⟨e,?_⟩
      obtain ⟨⟨a,b⟩,k⟩ := Sym2.mk_surjective (G.ends e)
      change s(a,b) = G.ends e at k
      simpa [enlarge,← k] using h
    simp [enlarge] at h
  rintro ⟨e,h⟩
  exact ⟨inl e,by simp [enlarge,h]⟩

theorem universal_adj (x : V ⊕ U) (u : U) (n : x ≠ inr u) :
    (G.enlarge U).Adj x (inr u) := ⟨inr ⟨(x,u),n⟩,rfl⟩

variable {G} {T : Set (V ⊕ U)} {C : Set V}

theorem enlarge_loopless (l : G.Loopless) (U : Type*) : (G.enlarge U).Loopless := by
  rintro (e|p)
  · have k := l e
    obtain ⟨⟨a,b⟩,h⟩ := Sym2.mk_surjective (G.ends e)
    change s(a,b) = G.ends e at h
    simpa [Loop,enlarge,← h] using k
  simpa [Loop,enlarge] using p.property

theorem part_left (h : ∀ u : U, inr u ∈ T) :
    (G.enlarge U).PartAfter T (inl '' C) ↔ G.PartAfter (inl ⁻¹' T) C := by
  constructor
  · intro t
    refine ⟨image_nonempty.mp t.ne,fun x a => t.outside _ (mem_image_of_mem _ a),?_,?_⟩
    · intro P s x i y j m
      let Q : V ⊕ U → Prop := Sum.elim P (fun _ => False)
      have b : (G.enlarge U).StableOn (inl '' C) Q := by
        rintro _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ a
        exact s x i y j ((G.old_adj _ _).mp a)
      exact t.linked Q b _ ⟨_,i,rfl⟩ _ ⟨_,j,rfl⟩ m
    intro x i y j a
    exact (Sum.inl_injective.mem_set_image).mp
      (t.closed _ ⟨_,i,rfl⟩ _ j ((G.old_adj _ _).mpr a))
  intro t
  refine ⟨t.ne.image _,?_,?_,?_⟩
  · rintro _ ⟨x,i,rfl⟩
    exact t.outside _ i
  · rintro P s _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩ m
    exact t.linked (P ∘ inl)
      (fun _ u _ v a => s _ ⟨_,u,rfl⟩ _ ⟨_,v,rfl⟩ ((G.old_adj _ _).mpr a)) x i y j m
  rintro _ ⟨x,i,rfl⟩ (y|u) j a
  · exact ⟨y,t.closed x i y j ((G.old_adj _ _).mp a),rfl⟩
  exact False.elim (j (h u))

theorem enlarge_odd (G : UGraph V E) (h : ∀ u : U, inr u ∈ T) :
    (G.enlarge U).oddCount T = G.oddCount (inl ⁻¹' T) := by
  rw [odd_count_eq,odd_count_eq,eq_comm]
  have w (C : Set V) : ((inl : V → V ⊕ U) '' C).ncard = C.ncard :=
    Sum.inl_injective.injOn.ncard_image
  refine ncard_congr (fun C _ => inl '' C)
    (fun C m => ⟨(part_left h).mpr m.1,by rw [w];exact m.2⟩)
    (fun _ _ _ _ e => image_injective.mpr Sum.inl_injective e) ?_
  rintro D ⟨a,b⟩
  have e : inl '' (inl ⁻¹' D) = D := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    rintro (x|u) k
    · exact ⟨_,k,rfl⟩
    exact False.elim (a.outside _ k (h u))
  rw [← e] at a b
  rw [w] at b
  exact ⟨_,⟨(part_left h).mp a,b⟩,e⟩

theorem enlarge_small (G : UGraph V E) {u : U} (a : inr u ∉ T) :
    (G.enlarge U).oddCount T ≤ 1 := by
  have m (C : Set (V ⊕ U)) (c : C ∈ (G.enlarge U).oddParts T) : inr u ∈ C := by
    obtain ⟨x,h⟩ := c.1.ne
    by_cases n : x = inr u
    · exact n ▸ h
    exact c.1.closed _ h _ a (G.universal_adj _ _ n)
  rw [odd_count_eq]
  have s : ((G.enlarge U).oddParts T).Subsingleton :=
    fun _ i _ j => i.1.same j.1 (m _ i) (m _ j)
  exact (ncard_le_one s.finite).mpr s

end
end Xu.UGraph
