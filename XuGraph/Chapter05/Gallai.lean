import XuGraph.Chapter05.EdgeCover

namespace Xu.UGraph
open Set
noncomputable section

variable {V E : Type*} {G : UGraph V E} [Finite E] {B M : Set E}

theorem LargestIn.attach (h : G.LargestIn B M) (b : G.EdgeCover B) :
    ∃ f : G.Unmatched M → E, Function.Injective f ∧
      (∀ x : G.Unmatched M, f x ∈ B \ M ∧ G.Inc (f x) x.val) ∧
      G.EdgeCover (M ∪ range f) := by
  choose f m i using fun x : G.Unmatched M => b.2 x.val trivial
  have t (x) : f x ∉ M := fun a => x.property ⟨_,a,i x⟩
  refine ⟨f,?_,fun x => ⟨⟨m x,t x⟩,i x⟩,?_⟩
  · intro x y e
    obtain ⟨v,p,q⟩ := h.touches (m x)
    obtain ⟨w,r⟩ := Sym2.mem_iff_exists.mp p
    have u (z : G.Unmatched M) (j : G.Inc (f x) z.val) : z.val = w := by
      rw [Inc,r,Sym2.mem_iff] at j
      exact j.resolve_left (fun a => z.property (a.symm ▸ q))
    exact Subtype.ext ((u x (i x)).trans (u y (e.symm ▸ i y)).symm)
  have a (x) : G.Saturated (M ∪ range f) x := by
    by_cases r : G.Saturated M x
    · obtain ⟨e,j,k⟩ := r
      exact ⟨_,.inl j,k⟩
    let z : G.Unmatched M := ⟨x,r⟩
    exact ⟨f z,.inr (mem_range_self _),i z⟩
  obtain ⟨x⟩ := G.vertices
  obtain ⟨e,j,_⟩ := a x
  exact ⟨⟨e,j⟩,fun v _ => a v⟩

variable [Finite V]

theorem LargestIn.complete (h : G.LargestIn B M) (b : G.EdgeCover B) (l : G.Loopless) :
    ∃ A ⊆ B, M ⊆ A ∧ G.EdgeCover A ∧ M.ncard + A.ncard = Nat.card V := by
  obtain ⟨f,j,m,c⟩ := h.attach b
  have d : Disjoint M (range f) := disjoint_left.mpr (by
    rintro _ a ⟨x,rfl⟩
    exact (m x).1.2 a)
  refine ⟨_,union_subset h.1 (range_subset_iff.mpr fun x => (m x).1.1),subset_union_left,c,?_⟩
  have u := ncard_le_card (G.matchedPoints M)
  rw [ncard_union_eq d,ncard_range_of_injective j,Nat.card_coe_set_eq,
    Unmatched,ncard_compl,h.2.1.count l]
  rw [h.2.1.count l] at u
  omega

theorem MaximumMatching.cover (m : G.MaximumMatching M) (a : G.NoIsolates) :
    ∃ B, M ⊆ B ∧ G.EdgeCover B ∧ M.ncard + B.ncard = Nat.card V := by
  obtain ⟨B,_,t⟩ := m.largest.complete a.cover m.1.1
  exact ⟨_,t⟩

theorem EdgeCover.gallai_lower (c : G.EdgeCover B) (l : G.Loopless) :
    Nat.card V ≤ G.matchNumber + B.ncard := by
  haveI := c.no_isolates.nonempty
  obtain ⟨M,m⟩ := G.largest_in B
  obtain ⟨A,i,_,_,p⟩ := m.complete c l
  obtain ⟨N,u⟩ := maximum_exists l
  rw [← p,u.number]
  exact Nat.add_le_add (u.dominates m.2.1) (ncard_le_ncard i)

theorem gallai_edges (l : G.Loopless) (a : G.NoIsolates) :
    G.matchNumber + G.edgeCoverNumber = Nat.card V := by
  haveI := a.nonempty
  obtain ⟨B,c⟩ := minimum_edge_exists a
  obtain ⟨M,m⟩ := maximum_exists l
  obtain ⟨A,_,t,k⟩ := m.cover a
  refine le_antisymm ?_ (by rw [c.number];exact c.1.gallai_lower l)
  rw [m.number]
  exact (Nat.add_le_add_left t.bound _).trans_eq k

theorem MaximumMatching.to_cover (m : G.MaximumMatching M) (a : G.NoIsolates) :
    ∃ B, M ⊆ B ∧ G.MinimumEdgeCover B := by
  obtain ⟨B,s,t,r⟩ := m.cover a
  refine ⟨B,s,t,fun T h => ?_⟩
  have i := h.gallai_lower m.1.1
  rw [m.number] at i
  omega

theorem MinimumEdgeCover.to_matching (c : G.MinimumEdgeCover B) (l : G.Loopless) :
    ∃ M ⊆ B, G.MaximumMatching M := by
  obtain ⟨M,m⟩ := G.largest_in B
  obtain ⟨A,i,_,_,p⟩ := m.complete c.1 l
  have h := gallai_edges l c.1.no_isolates
  rw [c.number] at h
  have k := ncard_le_ncard i
  haveI := c.1.no_isolates.nonempty
  obtain ⟨N,n⟩ := maximum_exists l
  rw [n.number] at h
  have z := (ncard_pos (Set.toFinite _)).mpr n.1.2.1
  exact ⟨_,m.1,m.2.1.matching l ((ncard_pos (Set.toFinite _)).mp (by omega)),
    fun _ w => (n.2 _ w).trans (by omega)⟩

theorem matching_edge_cover (l : G.Loopless) (a : G.NoIsolates) :
    G.matchNumber ≤ G.edgeCoverNumber ∧
      (G.matchNumber = G.edgeCoverNumber ↔ ∃ M, G.PerfectMatching M) := by
  haveI := a.nonempty
  obtain ⟨M,m⟩ := maximum_exists l
  have v := gallai_edges l a
  rw [m.number] at v ⊢
  have r := m.1.bound
  refine ⟨by omega,fun t => ⟨_,m.1.perfect_iff.mpr (by omega)⟩,?_⟩
  rintro ⟨N,n⟩
  have k := n.maximum.number
  rw [m.number] at k
  have s := n.count
  omega

theorem Bipartite.independence_eq_cover (b : G.Bipartite) (a : G.NoIsolates) :
    G.independenceNumber = G.edgeCoverNumber := by
  obtain ⟨B⟩ := Sides.iff_bipartite.mpr b
  have u := gallai_vertices B.no_loops
  have v := gallai_edges B.no_loops a
  rw [b.konig] at v
  omega

end
end Xu.UGraph
