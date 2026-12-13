import XuGraph.Chapter03.FaryCollapse

namespace Xu.Fary
open Set UGraph
open scoped Classical

variable {V E : Type*} {G : UGraph V E} {r x : V} {D : Finset E} {n : r ≠ x}

theorem Kept.to_contraction (k : Kept G r x D) {e : E} (h : G.ends e = s(r,x))
    {u v} (i : (shrink G n D).Adj u v) : (G.contractEdge e n h).Adj u v := by
  obtain ⟨d,j⟩ := i
  have a : d.val ≠ e := by
    intro w
    exact (k.unique _ d.property _ ((w ▸ h : G.ends d.val = _).trans Sym2.eq_swap)).1 rfl
  exact ⟨⟨_,a⟩,j⟩

theorem Kept.remains (k : Kept G r x D) (n : r ≠ x) {u v : V}
    (i : u ≠ x) (j : v ≠ x) (h : G.Adj u v) :
    (shrink G n D).Adj (identifyEnds n u) (identifyEnds n v) := by
  obtain ⟨d,a⟩ := h
  exact ⟨⟨d,k.left _ _ _ a i j⟩,congrArg (Sym2.map (identifyEnds n)) a⟩

theorem Kept.neighbors (k : Kept G r x D) (s : G.Simple) (a : G.Adj r x) (n : r ≠ x)
    (u : {v // v ≠ x}) :
    (shrink G n D).Adj ⟨r,n⟩ u ↔ u.val ≠ r ∧ (G.Adj r u.val ∨ G.Adj x u.val) := by
  constructor
  · intro w
    have m := distinct_adj (k.simple s n) w
    have t : u.val ≠ r := fun z => m (Subtype.ext z.symm)
    obtain ⟨e,h⟩ := a
    refine ⟨t,?_⟩
    rcases (contract_distinct n h m).mp (k.to_contraction h w) with g|⟨_,g⟩|⟨b,_⟩
    · exact .inl g
    · exact .inr g
    exact (t b).elim
  rintro ⟨l,p⟩
  by_cases b : G.Adj r u.val
  · simpa only [identify_other n n,identify_val] using k.remains n n u.property b
  obtain ⟨d,t⟩ := p.resolve_left b
  refine ⟨⟨d,k.new _ _ t l b⟩,?_⟩
  change (G.ends d).map (identifyEnds n) = _
  rw [t,Sym2.map_mk,identify_self,identify_val]

theorem shrink_order [Fintype V] (G : UGraph V E) (n : r ≠ x) (D : Finset E) :
    (shrink G n D).order + 1 = G.order := by
  letI := G.vertices
  change Fintype.card {v // ¬ v = x} + 1 = Fintype.card V
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel Fintype.card_pos

theorem Kept.maximal [Fintype V] [Fintype E] (k : Kept G r x D)
    (h : D.card + 3 = G.size) (m : G.MaximalPlanar) (o : 4 ≤ G.order)
    (a : G.Adj r x) (n : r ≠ x) : (shrink G n D).MaximalPlanar := by
  have s := k.simple m.1 n
  obtain ⟨e,t⟩ := a
  have p : (shrink G n D).Planar :=
    (m.2.1.contract n t).of_adj s (Function.Embedding.refl _) (fun _ _ => k.to_contraction t)
  have z := shrink_order G n D
  apply maximal_of_size s p (by omega)
  have a := m.edges (by omega)
  have b : (shrink G n D).size = D.card := Fintype.card_coe D
  omega

end Xu.Fary
