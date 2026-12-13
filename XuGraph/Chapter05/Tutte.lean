import XuGraph.Chapter05.MatchedPoints

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {M : Set E} {x y : V}

def reduced (G : UGraph V E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.Adj x y
  symm _ _ h := ⟨h.1.symm,G.adj_symm h.2⟩
  loopless := ⟨fun _ a => a.1 rfl⟩

theorem Loopless.adj_iff (l : G.Loopless) : G.reduced.Adj x y ↔ G.Adj x y := by
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨e,k⟩ := h
  intro r
  apply l e
  rw [Loop,k,Sym2.mk_isDiag_iff,r]

def selected (G : UGraph V E) (l : G.Loopless) (M : Set E) : G.reduced.Subgraph where
  verts := G.matchedPoints M
  Adj u v := ∃ e ∈ M, G.ends e = s(u,v)
  adj_sub := by rintro _ _ ⟨e,_,k⟩;exact l.adj_iff.mpr ⟨e,k⟩
  edge_vert := by rintro _ _ ⟨e,m,k⟩;exact saturated_iff.mpr ⟨e,m,_,k⟩
  symm := by rintro _ _ ⟨e,m,k⟩;exact ⟨e,m,k.trans Sym2.eq_swap⟩

theorem PerfectMatching.reduced (h : G.PerfectMatching M) :
    (G.selected h.1.1 M).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro x
  obtain ⟨e,m,y,k⟩ := saturated_iff.mp (h.2 x (mem_univ _))
  refine ⟨y,⟨e,m,k⟩,?_⟩
  rintro z ⟨f,n,r⟩
  have u := h.1.free m n (x := x) (by simp [Inc,k]) (by simp [Inc,r])
  subst f
  rcases Sym2.eq_iff.mp (r.symm.trans k) with g|g
  · exact g.2
  exact g.2.trans g.1

theorem representative (G : UGraph V E) (M : G.reduced.Subgraph) (p : M.edgeSet) :
    ∃ e, G.ends e = p.val := by
  obtain ⟨p,m⟩ := p
  induction p using Sym2.ind with
  | _ a b =>
    exact (M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp m)).2

theorem lift_perfect (l : G.Loopless) {N : G.reduced.Subgraph} (p : N.IsPerfectMatching) :
    ∃ M, G.PerfectMatching M := by
  choose f k using G.representative N
  have reach (x) : G.Saturated (range f) x := by
    obtain ⟨y,r,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp p x
    let a : N.edgeSet := ⟨s(x,y),SimpleGraph.Subgraph.mem_edgeSet.mpr r⟩
    exact saturated_iff.mpr ⟨f a,mem_range_self a,y,k a⟩
  have free : G.FreeEdges (range f) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ x m n
    rw [Inc,k] at m n
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp m
    obtain ⟨z,ez⟩ := Sym2.mem_iff_exists.mp n
    have my : N.Adj x y := SimpleGraph.Subgraph.mem_edgeSet.mp (ey ▸ a.property)
    have mz : N.Adj x z := SimpleGraph.Subgraph.mem_edgeSet.mp (ez ▸ b.property)
    have q := p.1.eq_of_adj_left my mz
    exact congrArg f (Subtype.ext (by rw [ey,ez,q]))
  obtain ⟨x⟩ := G.vertices
  obtain ⟨e,m,_⟩ := reach x
  exact ⟨_,free.matching l ⟨e,m⟩,fun x _ => reach x⟩

theorem reduced_perfect (l : G.Loopless) : (∃ M, G.PerfectMatching M) ↔
    ∃ N : G.reduced.Subgraph, N.IsPerfectMatching :=
  ⟨by rintro ⟨M,h⟩;exact ⟨_,h.reduced⟩,by rintro ⟨N,h⟩;exact lift_perfect l h⟩

def afterDeleting (G : UGraph V E) (S : Set V) := (⊤ : G.reduced.Subgraph).deleteVerts S

def oddCount (G : UGraph V E) (S : Set V) := (G.afterDeleting S).coe.oddComponents.ncard

def TutteCondition (G : UGraph V E) := ∀ S : Set V, G.oddCount S ≤ S.ncard

theorem tutte [Finite V] (l : G.Loopless) :
    (∃ M, G.PerfectMatching M) ↔ G.TutteCondition :=
  (reduced_perfect l).trans (Xu.tutte_simple G.reduced)

end
end Xu.UGraph
