import XuGraph.Chapter05.TutteBarrier

namespace Xu.UGraph
open Set
noncomputable section
variable {V E I : Type*} {G : UGraph V E} {T S : Set V}

def Pairable (G : UGraph V E) (T : Set V) := ∃ M, G.FreeEdges M ∧ G.matchedPoints M = T

theorem pair_empty (G : UGraph V E) : G.Pairable ∅ := by
  refine ⟨∅,fun _ i => i.elim,?_⟩
  ext
  simp [matchedPoints,Saturated]

theorem pair_adj {x y : V} (a : G.Adj x y) : G.Pairable {x,y} := by
  obtain ⟨e,r⟩ := a
  refine ⟨{e},fun _ i _ j _ _ _ => (mem_singleton_iff.mp i).trans (mem_singleton_iff.mp j).symm,?_⟩
  ext v
  simp [matchedPoints,Saturated,Inc,r]

theorem Pairable.union (m : G.Pairable S) (n : G.Pairable T)
    (d : Disjoint S T) : G.Pairable (S ∪ T) := by
  obtain ⟨M,u,rfl⟩ := m
  obtain ⟨N,v,rfl⟩ := n
  refine ⟨M ∪ N,?_,?_⟩
  · rintro e (i|i) f (j|j) x p q
    · exact u i j p q
    · exact (disjoint_left.mp d (show x ∈ G.matchedPoints M from ⟨e,i,p⟩) ⟨f,j,q⟩).elim
    · exact (disjoint_left.mp d (show x ∈ G.matchedPoints M from ⟨f,j,q⟩) ⟨e,i,p⟩).elim
    exact v i j p q
  ext x
  simp only [matchedPoints,mem_setOf_eq,Saturated,mem_union]
  grind

theorem pair_family (S : I → Set V) (a : ∀ i, G.Pairable (S i))
    (u : ∀ x, ∃ i, x ∈ S i) (j : ∀ i t x, x ∈ S i → x ∈ S t → i = t) :
    G.Pairable univ := by
  choose f b k using a
  refine ⟨⋃ i, f i,?_,eq_univ_of_forall fun x => ?_⟩
  · intro e v g w x r s
    obtain ⟨i,p⟩ := mem_iUnion.mp v
    obtain ⟨t,q⟩ := mem_iUnion.mp w
    have h := j i t x (by rw [← k];exact ⟨e,p,r⟩) (by rw [← k];exact ⟨g,q,s⟩)
    exact b i p (h.symm ▸ q) r s
  obtain ⟨i,p⟩ := u x
  rw [← k] at p
  obtain ⟨e,m,l⟩ := p
  exact ⟨e,mem_iUnion.mpr ⟨_,m⟩,l⟩

theorem Pairable.perfect (l : G.Loopless) (p : G.Pairable univ) :
    ∃ M, G.PerfectMatching M := by
  obtain ⟨M,h,r⟩ := p
  have s : G.Saturates M univ := fun x t => show x ∈ G.matchedPoints M by rwa [r]
  obtain ⟨x⟩ := G.vertices
  obtain ⟨e,m,_⟩ := s x trivial
  exact ⟨M,h.matching l ⟨e,m⟩,s⟩

theorem Pairable.lift {H : Subgraph G.Inc} (p : (G.restrict H).Pairable univ) :
    G.Pairable H.verts := by
  obtain ⟨M,f,t⟩ := p
  have k (e : H.edges) (x : V) : G.Inc e.val x ↔
      ∃ v : H.verts, (G.restrict H).Inc e v ∧ v.val = x := by
    rw [Inc,← G.restrict_ends H e,Sym2.mem_map]
    rfl
  refine ⟨Subtype.val '' M,?_,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨e,m,rfl⟩ _ ⟨g,n,rfl⟩ x i j
    obtain ⟨v,l,rfl⟩ := (k e x).mp i
    obtain ⟨w,o,z⟩ := (k g _).mp j
    exact congrArg Subtype.val (f m n l ((Subtype.ext z : w = v) ▸ o))
  · rintro x ⟨_,⟨e,_,rfl⟩,i⟩
    exact H.closed e.property i
  intro x i
  let v : H.verts := ⟨x,i⟩
  have a : v ∈ (G.restrict H).matchedPoints M := by rw [t];trivial
  obtain ⟨e,m,w⟩ := a
  exact ⟨_,mem_image_of_mem _ m,(k e _).mpr ⟨v,w,rfl⟩⟩

theorem Loopless.restrict (l : G.Loopless) (H : Subgraph G.Inc) : (G.restrict H).Loopless := by
  intro e h
  obtain ⟨⟨x,y⟩,r⟩ := Sym2.mk_surjective ((G.restrict H).ends e)
  change s(x,y) = (G.restrict H).ends e at r
  rw [Loop,← r,Sym2.mk_isDiag_iff] at h
  apply l e.val
  rw [Loop,← G.restrict_ends H e,← r,h,Sym2.map_mk,Sym2.mk_isDiag_iff]

end
end Xu.UGraph
