import XuGraph.Chapter05.MatchingNetwork

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {M : Set E} {T : Set V}

def Hits (G : UGraph V E) (T : Set V) := ∀ e, ∃ x ∈ T, G.Inc e x

theorem Hits.cover [Nonempty E] (h : G.Hits T) (l : G.Loopless) : G.VertexCover T := by
  obtain ⟨x,n,_⟩ := h (Classical.arbitrary E)
  exact ⟨l,inferInstance,⟨x,n⟩,h⟩

theorem FreeEdges.weak [Finite V] (h : G.FreeEdges M) (k : G.Hits T) :
    M.ncard ≤ T.ncard := by
  choose p m g using k
  have i : InjOn p M := fun e a f b d => h a b (g e) (d.symm ▸ g f)
  rw [← i.ncard_image]
  exact ncard_le_ncard (image_subset_iff.mpr fun e _ => m e)

theorem optimal_pair [Finite V] [Finite E] (h : G.Matching M)
    (k : G.VertexCover T) (e : M.ncard = T.ncard) :
    G.MaximumMatching M ∧ G.MinimumCover T :=
  ⟨⟨h,fun _ a => (a.le_cover k).trans_eq e.symm⟩,
    ⟨k,fun _ b => e.symm.trans_le (h.le_cover b)⟩⟩

namespace Sides
variable (B : G.Sides)

theorem hits_iff : G.Hits T ↔ ∀ e, B.L e ∈ T ∨ B.R e ∈ T := by
  constructor
  · intro h e
    obtain ⟨x,m,k⟩ := h e
    rw [B.inc] at k
    rcases k with rfl|rfl
    · exact .inl m
    exact .inr m
  intro h e
  exact (h e).elim (fun u => ⟨_,u,B.incL e⟩) fun u => ⟨_,u,B.incR e⟩

theorem mixed (S : Set V) (s : S ⊆ B.X) : G.Hits ((B.X \ S) ∪ G.neighbors S) := by
  apply B.hits_iff.mpr
  intro e
  by_cases m : B.L e ∈ S
  · exact .inr (.inr (B.neighbor s m ⟨e,B.ends e⟩))
  exact .inl (.inl ⟨B.left e,m⟩)

theorem missing (h : G.Hits T) : G.neighbors (B.X \ T) ⊆ T \ B.X := by
  rintro y a
  obtain ⟨_,x,⟨lx,nt⟩,b⟩ := a
  obtain ⟨e,rfl,rfl⟩ := B.adjacent lx b
  exact ⟨(B.hits_iff.mp h e).resolve_left nt,fun f => B.diff f (B.right e) rfl⟩

theorem saturates_left : G.Saturates M B.X ↔ B.L '' M = B.X := by
  refine ⟨fun a => Subset.antisymm (image_subset_iff.mpr fun e _ => B.left e)
    (fun x u => (B.sat_X u).mp (a x u)),?_⟩
  exact fun r x u => (B.sat_X u).mpr (r.symm ▸ u)

theorem saturates_right : G.Saturates M B.Y ↔ B.R '' M = B.Y := by
  refine ⟨fun a => Subset.antisymm (image_subset_iff.mpr fun e _ => B.right e)
    (fun x u => (B.sat_Y u).mp (a x u)),?_⟩
  exact fun r x u => (B.sat_Y u).mpr (r.symm ▸ u)

variable [Finite V]

theorem bound (m : G.FreeEdges M) : M.ncard ≤ B.X.ncard := by
  rw [← (B.free_iff.mp m).1.ncard_image]
  exact ncard_le_ncard (image_subset_iff.mpr fun e _ => B.left e)

theorem saturation (m : G.FreeEdges M) :
    G.Saturates M B.X ↔ M.ncard = B.X.ncard := by
  rw [B.saturates_left,← (B.free_iff.mp m).1.ncard_image]
  exact ⟨fun r => congrArg Set.ncard r,fun r => eq_of_subset_of_ncard_le
    (image_subset_iff.mpr fun e _ => B.left e) r.ge⟩

theorem perfect (m : G.Matching M) : G.PerfectMatching M ↔
    G.Saturates M B.X ∧ B.X.ncard = B.Y.ncard := by
  have h : G.PerfectMatching M ↔ G.Saturates M B.X ∧ G.Saturates M B.Y := by
    exact ⟨fun a => ⟨fun x _ => a.2 x trivial,fun x _ => a.2 x trivial⟩,
      fun a => ⟨m,fun x _ => (B.total x).elim (a.1 x) (a.2 x)⟩⟩
  rw [h,B.saturation m.free,show G.Saturates M B.Y ↔ M.ncard = B.Y.ncard from
    B.flip.saturation m.free]
  omega

def Hall := ∀ S ⊆ B.X, S.ncard ≤ (G.neighbors S).ncard

theorem hall_bound (h : B.Hall) (c : G.Hits T) : B.X.ncard ≤ T.ncard := by
  have a := (h _ (diff_subset (t := T))).trans (ncard_le_ncard (B.missing c))
  have b := ncard_inter_add_ncard_diff_eq_ncard B.X T
  rw [inter_comm] at b
  have d := ncard_inter_add_ncard_diff_eq_ncard T B.X
  omega

theorem hall_necessary (m : G.FreeEdges M) (a : G.Saturates M B.X) : B.Hall := by
  intro S s
  have h := (m.weak (B.mixed S s)).trans (ncard_union_le _ _)
  rw [(B.saturation m).mp a] at h
  have e := ncard_diff_add_ncard_of_subset s
  omega

variable [Finite E]

theorem from_menger :
    ∃ M T, G.FreeEdges M ∧ G.Hits T ∧ M.ncard = T.ncard ∧
      M.ncard = Chain.zeta B.network.step start stop ∧
      T.ncard = Chain.kappa B.network.step start stop := by
  classical
  letI := Fintype.ofFinite (Node V)
  letI := Fintype.ofFinite B.Links
  have d : (start : Node V) ≠ stop := by simp [start,stop]
  have w := Chain.separator_exists (R := B.network.step) d (fun e m => B.no_arc ⟨e,m⟩)
  obtain ⟨T,a,b⟩ := Chain.min_separator w
  obtain ⟨M,h,k⟩ := B.edges_of_paths (B.network.vertex_realize d B.no_arc)
  have l := (B.separator_count a.1).trans b
  exact ⟨M,_,h,B.separator_hits a.1,k.trans l.symm,k.trans (B.network.vertex_menger d B.no_arc).symm,l⟩

include B in
theorem konig [Nonempty E] : G.matchNumber = G.coverNumber := by
  obtain ⟨M,T,m,t,k,_⟩ := B.from_menger
  have c := t.cover B.no_loops
  have a := m.matching B.no_loops ((ncard_pos (Set.toFinite _)).mp (k.symm ▸ (ncard_pos (Set.toFinite _)).mpr c.2.2.1))
  obtain ⟨u,v⟩ := optimal_pair a c k
  exact u.number.trans (k.trans v.number.symm)

theorem hall : (∃ M, G.Matching M ∧ G.Saturates M B.X) ↔ B.Hall := by
  refine ⟨by rintro ⟨_,m,h⟩;exact B.hall_necessary m.free h,fun h => ?_⟩
  obtain ⟨M,T,m,c,k,_⟩ := B.from_menger
  have eq := le_antisymm (B.bound m) ((B.hall_bound h c).trans_eq k.symm)
  have a := (ncard_pos (Set.toFinite _)).mpr B.xne
  rw [← eq] at a
  exact ⟨M,m.matching B.no_loops ((ncard_pos (Set.toFinite _)).mp a),(B.saturation m).mpr eq⟩

theorem marriage : (∃ M, G.PerfectMatching M) ↔ B.X.ncard = B.Y.ncard ∧ B.Hall := by
  constructor
  · rintro ⟨M,a⟩
    obtain ⟨s,b⟩ := (B.perfect a.1).mp a
    exact ⟨b,B.hall.mp ⟨M,a.1,s⟩⟩
  rintro ⟨b,h⟩
  obtain ⟨M,m,s⟩ := B.hall.mpr h
  exact ⟨M,(B.perfect m).mpr ⟨s,b⟩⟩

end Sides
end
end Xu.UGraph
