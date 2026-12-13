import XuGraph.Chapter05.Independent
import XuGraph.Chapter05.Berge

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {B M : Set E}

def EdgeCover (G : UGraph V E) (B : Set E) := B.Nonempty ∧ G.Saturates B univ

def MinimumEdgeCover [Finite E] (G : UGraph V E) (B : Set E) :=
  G.EdgeCover B ∧ ∀ F, G.EdgeCover F → B.ncard ≤ F.ncard

def edgeCoverNumber (G : UGraph V E) := sInf {n : ℕ | ∃ B, G.EdgeCover B ∧ B.ncard = n}

def NoIsolates (G : UGraph V E) := ∀ x, ∃ e, G.Inc e x

theorem EdgeCover.no_isolates (c : G.EdgeCover B) : G.NoIsolates := by
  intro x
  obtain ⟨e,_,u⟩ := c.2 x trivial
  exact ⟨_,u⟩

theorem NoIsolates.nonempty (a : G.NoIsolates) : Nonempty E := by
  obtain ⟨x⟩ := G.vertices
  exact (a x).nonempty

theorem NoIsolates.cover (a : G.NoIsolates) : G.EdgeCover univ := by
  haveI := a.nonempty
  refine ⟨univ_nonempty,fun x _ => ?_⟩
  obtain ⟨e,h⟩ := a x
  exact ⟨e,trivial,h⟩

theorem incident_iff_pos (G : UGraph V E) [Fintype E] [DecidableEq V] (x : V) :
    (∃ e, G.Inc e x) ↔ 0 < G.degree x := by
  rw [degree,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  refine exists_congr fun e => ?_
  obtain ⟨⟨u,v⟩,h⟩ := Sym2.mk_surjective (G.ends e)
  change s(u,v) = G.ends e at h
  by_cases a : u = x <;> by_cases b : v = x <;> simp [Inc,← h,multiplicity,a,b]
  grind

theorem coverable (G : UGraph V E) [Fintype V] [Fintype E] [DecidableEq V] :
    G.NoIsolates ↔ 0 < G.minDegree := by
  rw [minDegree,minValue,Finset.lt_inf'_iff]
  simp [NoIsolates,G.incident_iff_pos]

theorem edge_cover_iff (G : UGraph V E) [Fintype V] [Fintype E] [DecidableEq V] :
    (∃ B, G.EdgeCover B) ↔ 0 < G.minDegree :=
  (show (∃ B, G.EdgeCover B) ↔ G.NoIsolates from
    ⟨by rintro ⟨_,m⟩;exact m.no_isolates,fun t => ⟨_,t.cover⟩⟩).trans G.coverable

theorem EdgeCover.bound (h : G.EdgeCover B) : G.edgeCoverNumber ≤ B.ncard :=
  Nat.sInf_le ⟨_,h,rfl⟩

theorem PerfectMatching.edge_cover (m : G.PerfectMatching M) : G.EdgeCover M :=
  ⟨m.1.2.1,m.2⟩

theorem FreeEdges.extend (m : G.FreeEdges M) {e : E}
    (a : ∀ x, G.Inc e x → G.Unsaturated M x) : G.FreeEdges (insert e M) := by
  rintro _ (rfl|i) _ (rfl|j) x p q
  · rfl
  · exact (a _ p ⟨_,j,q⟩).elim
  · exact (a _ q ⟨_,i,p⟩).elim
  exact m i j p q

variable [Finite E]

theorem MinimumEdgeCover.number (c : G.MinimumEdgeCover B) : G.edgeCoverNumber = B.ncard := by
  apply IsLeast.csInf_eq
  exact ⟨⟨_,c.1,rfl⟩,by rintro _ ⟨_,h,rfl⟩;exact c.2 _ h⟩

theorem minimum_edge_exists (a : G.NoIsolates) : ∃ B, G.MinimumEdgeCover B := by
  obtain ⟨B,h,r⟩ := (Set.toFinite {B | G.EdgeCover B}).exists_minimalFor Set.ncard _ ⟨_,a.cover⟩
  exact ⟨B,h,fun _ c => le_of_not_gt fun w => w.not_ge (r c w.le)⟩

def LargestIn (G : UGraph V E) (B M : Set E) :=
  M ⊆ B ∧ G.FreeEdges M ∧ ∀ N ⊆ B, G.FreeEdges N → N.ncard ≤ M.ncard

theorem largest_in (G : UGraph V E) (B : Set E) : ∃ M, G.LargestIn B M := by
  obtain ⟨M,⟨s,h⟩,r⟩ := (Set.toFinite {M | M ⊆ B ∧ G.FreeEdges M}).exists_maximalFor Set.ncard _
    ⟨∅,empty_subset _,fun _ i => i.elim⟩
  exact ⟨M,s,h,fun _ t k => le_of_not_gt fun w => w.not_ge (r ⟨t,k⟩ w.le)⟩

theorem LargestIn.touches (m : G.LargestIn B M) {e : E} (h : e ∈ B) :
    ∃ x, G.Inc e x ∧ G.Saturated M x := by
  by_contra! n
  have i : e ∉ M := fun j => n _ (G.ends e).out_fst_mem ⟨_,j,(G.ends e).out_fst_mem⟩
  have k := m.2.2 _ (insert_subset h m.1) (m.2.1.extend n)
  rw [ncard_insert_of_notMem i] at k
  omega

theorem MaximumMatching.largest (m : G.MaximumMatching M) : G.LargestIn univ M :=
  ⟨subset_univ _,m.1.free,fun _ _ h => m.dominates h⟩

theorem MaximumMatching.unmatched_indep (m : G.MaximumMatching M) : G.IndepOn (G.Unmatched M) := by
  rintro x i y j ⟨e,w⟩
  obtain ⟨z,t,k⟩ := m.largest.touches (mem_univ e)
  rw [Inc,w,Sym2.mem_iff] at t
  exact t.elim (fun g => i (g ▸ k)) (fun g => j (g ▸ k))

end
end Xu.UGraph
