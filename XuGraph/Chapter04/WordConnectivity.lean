import XuGraph.Chapter04.WordPaths

namespace Xu
open Finset
variable {V E W F : Type*} {D : DGraph V E} {H : DGraph W F} {x y : V} {k n d : ℕ}

theorem DGraph.Iso.move (i : D.Iso H) (p : D.DirectedWalk x y) :
    ∃ q : H.DirectedWalk (i.vertex x) (i.vertex y), q.vertices = p.vertices.map i.vertex ∧
      q.edges = p.edges.map i.edge := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | @cons a b c e h p ih =>
    obtain ⟨q,v,t⟩ := ih
    have r : H.ends (i.edge e) = (i.vertex a,i.vertex b) := by
      rw [i.map_ends,DGraph.tail,DGraph.head,h]
    exact ⟨.cons _ r q,congrArg (List.cons _) v,congrArg (List.cons _) t⟩

theorem DGraph.Iso.short_inner (i : D.Iso H) (a : x ≠ y) (r : Chain.ShortInner D.step x y k n) :
    Chain.ShortInner H.step (i.vertex x) (i.vertex y) k n := by
  obtain ⟨L,rfl,m,s⟩ := r
  choose g t u using fun p : D.DirectedWalk x y => i.move p
  have b := (List.nodup_flatMap.mp (D.family_edges m)).2
  refine ⟨L.map g,List.length_map g,⟨?_,?_,?_⟩,?_⟩
  · apply List.pairwise_map.mpr
    apply b.imp
    intro p q f z
    have eq := (u p).symm.trans ((congrArg Chain.edges z).trans (u q))
    have j := List.map_injective_iff.mpr i.edge.injective eq
    obtain ⟨e,w⟩ := List.exists_mem_of_ne_nil (l := p.edges)
      (fun t => a (p.zero_endpoints (by simp [Chain.length,t])))
    exact f w (j ▸ w)
  · apply List.pairwise_map.mpr
    apply m.apart.imp
    intro p q h w v z
    rw [t] at v z
    obtain ⟨r,j,rfl⟩ := List.mem_map.mp v
    obtain ⟨s,l,eq⟩ := List.mem_map.mp z
    obtain rfl := i.vertex.injective eq
    exact (h _ j l).imp (congrArg i.vertex) (congrArg i.vertex)
  · intro q w
    obtain ⟨p,j,rfl⟩ := List.mem_map.mp w
    rw [Chain.Simple,t]
    exact (m.simple _ j).map i.vertex.injective
  intro q w
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp w
  rw [Chain.length,u,List.length_map]
  exact s p j

theorem deBruijn_short (hd : 2 ≤ d) (hn : 1 ≤ n)
    (x y : (freeLetters d hd).Word (n-1)) (a : x ≠ y) :
    Chain.ShortInner (deBruijnWords d n hd hn).step x y (d-1) (n+1) := by
  rw [show n+1 = n-1+2 by omega]
  exact FreeWord.routes hd _ _ _ a

theorem deBruijn_routes (hd : 2 ≤ d) (hn : 1 ≤ n) (x y : (deBruijn d n hd hn).V) (a : x ≠ y) :
    Chain.ShortInner (deBruijn d n hd hn).graph.step x y (d-1) (n+1) := by
  obtain ⟨i⟩ := (deBruijn_word_iso hd hn).symm
  obtain ⟨x,rfl⟩ := i.vertex.surjective x
  obtain ⟨y,rfl⟩ := i.vertex.surjective y
  have t : x ≠ y := fun h => a (congrArg i.vertex h)
  exact i.short_inner t (deBruijn_short hd hn x y t)

end Xu
