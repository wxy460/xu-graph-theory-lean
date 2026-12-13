import XuGraph.Chapter05.OddComponents
import XuGraph.Chapter05.MatchingDegree

namespace Xu.UGraph.Sides
open Set Sum
noncomputable section
variable {V E : Type*} {G : UGraph V E} (B : G.Sides)

def base : Set (V ⊕ V) := inl '' B.X
abbrev Clasp := {q : (V ⊕ V) × (V ⊕ V) // q.1 ∉ B.base ∧ q.2 ∉ B.base ∧ q.1 ≠ q.2}

def padded : UGraph (V ⊕ V) (E ⊕ B.Clasp) where
  vertices := ⟨inl (Classical.choice G.vertices)⟩
  ends
    | .inl e => s(inl (B.L e),inl (B.R e))
    | .inr q => s(q.val.1,q.val.2)

theorem padded_loopless : B.padded.Loopless := by
  rintro (e|q)
  · simp [Loop,padded,B.diff (B.left e) (B.right e)]
  simp [Loop,padded,q.property.2.2]

theorem padded_inc (e : E) (x : V) : B.padded.Inc (inl e) (inl x) ↔ G.Inc e x := by
  rw [B.inc]
  simp [Inc,padded]

theorem pull_back {M} (h : B.padded.PerfectMatching M) :
    G.Matching (inl ⁻¹' M) ∧ G.Saturates (inl ⁻¹' M) B.X := by
  have a : G.Saturates (inl ⁻¹' M) B.X := by
    intro x m
    obtain ⟨e|q,k,v⟩ := h.2 (inl x) trivial
    · exact ⟨_,k,(B.padded_inc e x).mp v⟩
    change inl x ∈ s(q.val.1,q.val.2) at v
    have i : inl x ∈ B.base := ⟨x,m,rfl⟩
    exact (Sym2.mem_iff.mp v).elim (fun t => (q.property.1 (t ▸ i)).elim)
      fun t => (q.property.2.1 (t ▸ i)).elim
  obtain ⟨x,t⟩ := B.xne
  obtain ⟨e,m,_⟩ := a x t
  refine ⟨FreeEdges.matching ?_ B.no_loops ⟨e,m⟩,a⟩
  intro i k j l x a b
  exact Sum.inl.inj (h.1.free k l ((B.padded_inc i x).mpr a) ((B.padded_inc j x).mpr b))

variable {S C D : Set (V ⊕ V)}

def blocked (S : Set (V ⊕ V)) := {x | x ∈ B.X ∧ ∀ y, G.Adj x y → inl y ∈ S}

theorem one_large (c : B.padded.PartAfter S C) (d : B.padded.PartAfter S D)
    (r : ¬C ⊆ B.base) (s : ¬D ⊆ B.base) : C = D := by
  obtain ⟨x,i,u⟩ := not_subset.mp r
  obtain ⟨y,j,v⟩ := not_subset.mp s
  by_cases h : x = y
  · exact c.same d i (h.symm ▸ j)
  exact c.same d (c.closed x i y (d.outside _ j) ⟨inr ⟨(x,y),u,v,h⟩,rfl⟩) j

theorem isolated_choice (c : B.padded.PartAfter S C) (t : C ⊆ B.base) :
    ∃ x : B.blocked S, inl x.val ∈ C := by
  obtain ⟨v,r⟩ := c.ne
  obtain ⟨x,i,rfl⟩ := t r
  refine ⟨⟨x,i,?_⟩,r⟩
  intro y a
  obtain ⟨e,rfl,rfl⟩ := B.adjacent i a
  by_contra k
  have u := c.closed _ r _ k ⟨inl e,rfl⟩
  obtain ⟨z,m,h⟩ := t u
  exact B.diff m (B.right e) (Sum.inl.inj h)

variable [Finite V]

theorem padded_bound (S : Set (V ⊕ V)) :
    B.padded.oddCount S ≤ (B.blocked S).ncard + 1 := by
  classical
  let A := B.padded.oddParts S
  let f (c : A) : Option (B.blocked S) :=
    if t : c.val ⊆ B.base then some (B.isolated_choice c.property.1 t).choose else none
  have k : Function.Injective f := by
    intro c d e
    unfold f at e
    split at e <;> split at e
    · rename_i h g
      have a := (B.isolated_choice c.property.1 h).choose_spec
      rw [Option.some.inj e] at a
      exact Subtype.ext (c.property.1.same d.property.1 a
        (B.isolated_choice d.property.1 g).choose_spec)
    · contradiction
    · contradiction
    exact Subtype.ext (B.one_large c.property.1 d.property.1 (by assumption) (by assumption))
  have h := Nat.card_le_card_of_injective f k
  letI := Fintype.ofFinite (B.blocked S)
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_option,
    ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
  rw [B.padded.odd_count_eq]
  exact h

theorem padded_tutte (h : B.Hall) : B.padded.TutteCondition := by
  intro S
  have n : inl '' G.neighbors (B.blocked S) ⊆ S := by
    rintro _ ⟨y,⟨_,x,t,a⟩,rfl⟩
    exact t.2 y a
  have b := ncard_le_ncard n
  rw [Sum.inl_injective.injOn.ncard_image] at b
  have c := h (B.blocked S) (fun _ m => m.1)
  have d := B.padded_bound S
  have e := B.padded.odd_parity S
  have p := ncard_le_card S
  rw [Nat.card_sum] at p
  simp only [Nat.odd_iff,Nat.card_sum] at e
  omega

theorem hall_from_tutte (u : B.padded.TutteCondition → ∃ M, B.padded.PerfectMatching M) :
    (∃ M, G.Matching M ∧ G.Saturates M B.X) ↔ B.Hall := by
  refine ⟨by rintro ⟨_,a,b⟩;exact B.hall_necessary a.free b,fun h => ?_⟩
  obtain ⟨_,m⟩ := u (B.padded_tutte h)
  exact ⟨_,B.pull_back m⟩

theorem hall_via_tutte : (∃ M, G.Matching M ∧ G.Saturates M B.X) ↔ B.Hall :=
  B.hall_from_tutte (tutte B.padded_loopless).mpr

theorem hall_from_konig [Finite E] (k : G.matchNumber = G.coverNumber) :
    (∃ M, G.Matching M ∧ G.Saturates M B.X) ↔ B.Hall := by
  refine ⟨by rintro ⟨_,m,t⟩; exact B.hall_necessary m.free t,fun h => ?_⟩
  have a := h _ (Subset.refl B.X)
  obtain ⟨y,_,x,_,e,_⟩ := nonempty_of_ncard_ne_zero
    ((lt_of_lt_of_le ((ncard_pos (Set.toFinite _)).mpr B.xne) a).ne')
  haveI : Nonempty E := ⟨e⟩
  obtain ⟨M,m⟩ := maximum_exists B.no_loops
  obtain ⟨T,t⟩ := minimum_cover_exists B.no_loops
  rw [m.number,t.number] at k
  exact ⟨M,m.1,(B.saturation m.1.free).mpr
    (le_antisymm (B.bound m.1.free) ((B.hall_bound h t.1.2.2.2).trans_eq k.symm))⟩

theorem hall_via_konig [Finite E] : (∃ M, G.Matching M ∧ G.Saturates M B.X) ↔ B.Hall :=
  B.hall_from_konig (Bipartite.konig (iff_bipartite.mp ⟨B⟩))

end
end Xu.UGraph.Sides
