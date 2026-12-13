import XuGraph.Chapter05.Matching
import XuGraph.Chapter01.Operations
import XuGraph.Chapter01.LineGraph

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {M N : Set E} {x y : V} {e f : E}

def Unsaturated (G : UGraph V E) (M : Set E) (x : V) := ¬ G.Saturated M x

def FreeEdges (G : UGraph V E) (M : Set E) : Prop :=
  ∀ ⦃e⦄, e ∈ M → ∀ ⦃f⦄, f ∈ M → ∀ ⦃x⦄, G.Inc e x → G.Inc f x → e = f

theorem Matching.free (h : G.Matching M) : G.FreeEdges M := by
  intro e m f n x i j
  exact of_not_not fun q => h.2.2 e m f n q ⟨q,x,i,j⟩

theorem FreeEdges.matching (h : G.FreeEdges M) (l : G.Loopless) (m : M.Nonempty) :
    G.Matching M :=
  ⟨l,m,by rintro _ a _ b n ⟨_,_,c,d⟩;exact n (h a b c d)⟩

theorem FreeEdges.subset (h : G.FreeEdges M) (s : N ⊆ M) : G.FreeEdges N :=
  fun _ a _ b _ c d => h (s a) (s b) c d

theorem Matching.singleton (l : G.Loopless) (e : E) : G.Matching {e} :=
  FreeEdges.matching (fun _ a _ b _ _ _ => (mem_singleton_iff.mp a).trans
    (mem_singleton_iff.mp b).symm) l (singleton_nonempty _)

theorem Matching.not_loop (h : G.Matching M) (k : G.ends e = s(x,y)) : x ≠ y := by
  intro r
  apply h.1 e
  rw [Loop,k,Sym2.mk_isDiag_iff,r]

def matchedPoints (G : UGraph V E) (M : Set E) := {x | G.Saturated M x}

theorem saturated_iff : G.Saturated M x ↔ ∃ e ∈ M, ∃ y, G.ends e = s(x,y) := by
  simp only [Saturated,Inc,Sym2.mem_iff_exists]

theorem matching_exists [Nonempty E] (l : G.Loopless) : ∃ M, G.Matching M :=
  ⟨_,Matching.singleton l (Classical.arbitrary E)⟩

theorem maximum_exists [Finite E] [Nonempty E] (l : G.Loopless) : ∃ M, G.MaximumMatching M := by
  classical
  obtain ⟨M,a,k⟩ := (Set.toFinite {M | G.Matching M}).exists_maximalFor Set.ncard _
    (matching_exists l)
  exact ⟨M,a,fun N n => le_of_not_gt fun w => w.not_ge (k n w.le)⟩

theorem minimum_cover_exists [Finite V] [Nonempty E] (l : G.Loopless) :
    ∃ S, G.MinimumCover S := by
  haveI := G.vertices
  have k : G.VertexCover univ := by
    refine ⟨l,‹Nonempty E›,univ_nonempty,fun e => ?_⟩
    exact ⟨(G.ends e).out.1,mem_univ _,Sym2.mem_iff_exists.mpr ⟨_,(G.ends e).out_eq.symm⟩⟩
  obtain ⟨S,a,b⟩ := (Set.toFinite {S | G.VertexCover S}).exists_minimalFor Set.ncard _ ⟨_,k⟩
  exact ⟨S,a,fun T n => le_of_not_gt fun w => w.not_ge (b n w.le)⟩

def matchNumber [Finite E] (G : UGraph V E) := sSup {n : ℕ | ∃ M, G.Matching M ∧ M.ncard = n}
def coverNumber [Finite V] (G : UGraph V E) := sInf {n : ℕ | ∃ S, G.VertexCover S ∧ S.ncard = n}

theorem MaximumMatching.number [Finite E] (h : G.MaximumMatching M) :
    G.matchNumber = M.ncard := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨M,h.1,rfl⟩,by rintro n ⟨N,l,rfl⟩;exact h.2 N l⟩

theorem MinimumCover.number [Finite V] {S} (h : G.MinimumCover S) :
    G.coverNumber = S.ncard := by
  apply IsLeast.csInf_eq
  exact ⟨⟨S,h.1,rfl⟩,by rintro n ⟨T,l,rfl⟩;exact h.2 T l⟩

theorem Matching.le_cover [Finite V] (h : G.Matching M) {S} (k : G.VertexCover S) :
    M.ncard ≤ S.ncard := by
  choose p m g using k.2.2.2
  have i : InjOn p M := fun e a f b d => h.free a b (g e) (d.symm ▸ g f)
  rw [← i.ncard_image]
  exact ncard_le_ncard (image_subset_iff.mpr fun e _ => m e)

theorem matching_le_cover [Finite V] [Finite E] [Nonempty E] (l : G.Loopless) :
    G.matchNumber ≤ G.coverNumber := by
  obtain ⟨M,m⟩ := maximum_exists l
  obtain ⟨S,n⟩ := minimum_cover_exists l
  rw [m.number,n.number]
  exact m.1.le_cover n.1

end
end Xu.UGraph
