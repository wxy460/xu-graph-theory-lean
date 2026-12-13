import XuGraph.Chapter05.ChvatalErdos
import XuGraph.Chapter05.Ports
import XuGraph.Chapter05.Gallai
import XuGraph.Chapter01.EulerExamples

namespace Xu.UGraph
open Set
variable (X Y : Type*) [Nonempty X] [Nonempty Y]

theorem empty_independent_exception {V E : Type*} {G : UGraph V E} [Nonempty E]
    (l : G.Loopless) : ¬G.Independent ∅ ∧ G.VertexCover (∅ : Set V)ᶜ :=
  ⟨fun h => not_nonempty_empty h.2.1, Hits.cover
    (indep_iff_hits.mp (show G.IndepOn ∅ from fun _ i => i.elim)) l⟩

theorem completeBipartite_simple : (completeBipartite X Y).Simple := by
  refine ⟨(Ports.sides Prod.fst Prod.snd).no_loops,?_⟩
  rintro ⟨u,v⟩ ⟨x,y⟩ h
  simpa [completeBipartite,Sym2.eq_iff] using h

theorem biclique_incident : (completeBipartite X Y).NoIsolates := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  rintro (u|v)
  · exact ⟨(u,y),by simp [Inc,completeBipartite]⟩
  exact ⟨(x,v),by simp [Inc,completeBipartite]⟩

theorem biclique_parts : (completeBipartite X Y).Bipartite :=
  Sides.iff_bipartite.mp ⟨Ports.sides Prod.fst Prod.snd⟩

theorem biclique_numbers [Finite X] [Finite Y] :
    let G := completeBipartite X Y
    G.matchNumber = min (Nat.card X) (Nat.card Y) ∧
    G.independenceNumber = max (Nat.card X) (Nat.card Y) ∧ G.edgeCoverNumber = G.independenceNumber := by
  let G := completeBipartite X Y
  let B : G.Sides := Ports.sides Prod.fst Prod.snd
  have c : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ⟨(u,v),rfl⟩
  have i : B.X.ncard = Nat.card X := ncard_range_of_injective Sum.inl_injective
  have j : B.Y.ncard = Nat.card Y := ncard_range_of_injective Sum.inr_injective
  exact ⟨(B.biclique_values c).1.trans (congrArg₂ min i j),
    (B.biclique_independence c).trans (congrArg₂ max i j),
    ((biclique_parts X Y).independence_eq_cover (biclique_incident X Y)).symm⟩

theorem star_cover [Fintype Y] :
    let G := completeBipartite Unit Y
    G.matchNumber = 1 ∧ G.edgeCoverNumber = Fintype.card Y ∧ G.edgeCoverNumber = G.size := by
  have u := biclique_numbers Unit Y
  have m : 1 ≤ Fintype.card Y := Fintype.card_pos (α := Y)
  simp only [Nat.card_eq_fintype_card,Fintype.card_unit,min_eq_left m,max_eq_right m] at u
  simp [size,u.1,u.2.2,u.2.1]

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem biclique_min : (completeBipartite X Y).minDegree = min (Fintype.card X) (Fintype.card Y) := by
  let G := completeBipartite X Y
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [← right_degree X Y y]
      exact Finset.inf'_le _ (Finset.mem_univ _)
    rw [← left_degree X Y x]
    exact Finset.inf'_le _ (Finset.mem_univ _)
  refine Finset.le_inf' Finset.univ_nonempty _ (fun v _ => ?_)
  cases v with
  | inl v => rw [left_degree];exact min_le_right _ _
  | inr v => rw [right_degree];exact min_le_left _ _

theorem biclique_connectivity : (completeBipartite X Y).vertexConnectivity =
    min (Fintype.card X) (Fintype.card Y) := by
  let G := completeBipartite X Y
  refine le_antisymm (G.whitney_bounds.1.trans (G.whitney_bounds.2.trans_eq (biclique_min X Y))) ?_
  have i := Fintype.card_pos (α := X)
  have j := Fintype.card_pos (α := Y)
  refine (Chain.gap_criterion (R := G.step) (by rw [Fintype.card_sum];omega)).mpr ?_
  intro A B g
  obtain ⟨a,t⟩ := g.left
  obtain ⟨b,w⟩ := g.right
  have left (u : X) (v : Y) : G.Adj (.inl u) (.inr v) := ⟨(u,v),rfl⟩
  have part : ((A : Set (X ⊕ Y)) ∪ B) ⊆ range Sum.inl ∨
      ((A : Set (X ⊕ Y)) ∪ B) ⊆ range Sum.inr := by
    cases a with
    | inl a =>
      cases b with
      | inr b => exact (g.missing _ t _ w (left a b)).elim
      | inl b =>
        left
        rintro (z|z) h
        · exact ⟨z,rfl⟩
        exact (h.elim (fun m => g.missing _ m _ w (G.adj_symm (left b z)))
          (fun m => g.missing _ t _ m (left a z))).elim
    | inr a =>
      cases b with
      | inl b => exact (g.missing _ t _ w (G.adj_symm (left b a))).elim
      | inr b =>
        right
        rintro (z|z) h
        · exact (h.elim (fun m => g.missing _ m _ w (left z b))
            (fun m => g.missing _ t _ m (G.adj_symm (left z a)))).elim
        exact ⟨z,rfl⟩
  rw [Fintype.card_sum]
  rcases part with m|m
  · have k := ncard_le_ncard m
    rw [ncard_union_eq (Finset.disjoint_coe.mpr g.disjoint),ncard_coe_finset,ncard_coe_finset,
      ncard_range_of_injective Sum.inl_injective,Nat.card_eq_fintype_card] at k
    omega
  have k := ncard_le_ncard m
  rw [ncard_union_eq (Finset.disjoint_coe.mpr g.disjoint),ncard_coe_finset,ncard_coe_finset,
    ncard_range_of_injective Sum.inr_injective,Nat.card_eq_fintype_card] at k
  omega

theorem chvatal_sharp (n : ℕ) :
    let G := completeBipartite (Fin (n+1)) (Fin (n+2))
    G.Simple ∧ G.order = 2*n+3 ∧ G.DegreeSum (G.order-1) ∧ G.minDegree = G.order/2 ∧
    G.vertexConnectivity = n+1 ∧ G.independenceNumber = n+2 ∧ G.NonHamiltonian := by
  let G := completeBipartite (Fin (n+1)) (Fin (n+2))
  have o : G.order = 2*n+3 := by simp [order];omega
  have d : G.minDegree = n+1 := by simp [G,biclique_min]
  have k : G.vertexConnectivity = n+1 := by simp [G,biclique_connectivity]
  have a : G.independenceNumber = n+2 := by
    simpa using (biclique_numbers (Fin (n+1)) (Fin (n+2))).2.1
  exact ⟨completeBipartite_simple _ _,o,G.minDegree_sum (n := G.order-1) (by omega),by change G.minDegree = G.order/2;omega,
    k,a,G.odd_bipartite (biclique_parts _ _) ⟨n+1,by omega⟩⟩

end Xu.UGraph
