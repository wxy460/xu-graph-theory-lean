import XuGraph.Chapter03.Outerplanar
import XuGraph.Chapter03.PlaneComplement

namespace Xu.UGraph
open Set
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F}

def MaximalOuterplanar (G : UGraph V E) := G.Simple ∧ G.Outerplanar ∧
  ∀ x y, x ≠ y → ¬G.Adj x y → (G.addEdge x y).Nonouterplanar

theorem apex_add (G : UGraph V E) (x y : V) (u v : Option V) :
    (G.addEdge x y).apex.Adj u v ↔ (G.apex.addEdge (some x) (some y)).Adj u v := by
  constructor
  · rintro ⟨(_|e)|w,h⟩
    · exact ⟨none,h⟩
    · exact ⟨some (.inl e),h⟩
    exact ⟨some (.inr w),h⟩
  rintro ⟨_|(e|w),h⟩
  · exact ⟨.inl none,h⟩
  · exact ⟨.inl (some e),h⟩
  exact ⟨.inr w,h⟩

theorem MaximalOuterplanar.apex [Finite V] [Finite E] (p : G.MaximalOuterplanar) :
    G.apex.MaximalPlanar := by
  refine ⟨apex_simple p.1,p.2.1.apex,?_⟩
  rintro (_|x) (_|y) n m q
  · exact n rfl
  · exact m (G.apex_link y)
  · exact m (G.apex.adj_symm (G.apex_link x))
  exact p.2.2 x y (fun h => n (congrArg some h)) (fun a => m ((G.apex_adj _ _).mpr a))
    (outer_of_apex (q.of_loopless_adj (Function.Embedding.refl _)
      (fun _ _ _ a => (G.apex_add x y _ _).mp a)))

theorem apex_order [Fintype V] (G : UGraph V E) : G.apex.order = G.order + 1 :=
  Fintype.card_option

theorem apex_size [Fintype V] [Fintype E] (G : UGraph V E) :
    G.apex.size = G.size + G.order := Fintype.card_sum

variable [Fintype V] [Fintype E]

theorem Outerplanar.edges (p : G.Outerplanar) (s : G.Simple) (n : 2 ≤ G.order) :
    G.size + 3 ≤ 2 * G.order := by
  have a := p.apex.edges (apex_simple s) (by rw [apex_order];omega)
  rw [apex_order,apex_size] at a
  omega

theorem MaximalOuterplanar.edges (p : G.MaximalOuterplanar) (n : 2 ≤ G.order) :
    G.size + 3 = 2 * G.order := by
  have a := p.apex.edges (by rw [apex_order];omega)
  rw [apex_order,apex_size] at a
  omega

theorem outer_maximal_iff (s : G.Simple) (p : G.Outerplanar) (n : 2 ≤ G.order) :
    G.MaximalOuterplanar ↔ G.size + 3 = 2 * G.order := by
  refine ⟨fun m => m.edges n,fun h => ⟨s,p,?_⟩⟩
  intro x y d a q
  have k := q.edges (add_simple s d a) n
  have u : (G.addEdge x y).size = G.size + 1 := Fintype.card_option
  change (G.addEdge x y).size + 3 ≤ 2 * G.order at k
  omega

theorem Complements.nonouter_eight [Fintype F] (c : G.Complements H) (p : G.Outerplanar)
    (n : 8 ≤ G.order) : H.Nonouterplanar := by
  intro q
  have b := p.edges c.1 (by omega)
  have d : H.size + 3 ≤ 2 * G.order := q.edges c.2.1 (show 2 ≤ G.order by omega)
  have r := complete_edge_number c.complete
  change 2 * Fintype.card (E ⊕ F) = G.order * (G.order - 1) at r
  rw [Fintype.card_sum] at r
  unfold size at b d
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le n
  rw [t] at b d r
  rw [show 8 + k - 1 = 7 + k by omega] at r
  nlinarith

variable [DecidableEq V]

theorem apex_degree (s : G.Simple) (x : V) :
    G.apex.degree (some x) = G.degree x + 1 := by
  have d : {v | G.apex.Adj (some x) v} = insert none (some '' {v | G.Adj x v}) := by
    ext z
    cases z with
    | none => simp [G.apex.adj_symm (G.apex_link x)]
    | some v => simp [apex_adj]
  rw [← neighbor_count (apex_simple s),d,ncard_insert_of_notMem (by simp),
    ncard_image_of_injective _ (fun _ _ h => Option.some.inj h),neighbor_count s]

theorem MaximalOuterplanar.degree_two (p : G.MaximalOuterplanar) (n : 3 ≤ G.order)
    (x : V) : 2 ≤ G.degree x := by
  have a := p.apex.degree_three (by rw [apex_order];omega) (some x)
  rw [apex_degree p.1] at a
  omega

theorem Outerplanar.two_nonadjacent (p : G.Outerplanar) (s : G.Simple) (n : 4 ≤ G.order) :
    ∃ a b : V, a ≠ b ∧ ¬G.Adj a b ∧ G.degree a ≤ 2 ∧ G.degree b ≤ 2 := by
  classical
  have t : G.apex.maxDegree = G.apex.order - 1 := by
    letI := G.apex.vertices
    have q := (degree_universal (apex_simple s) none).mpr (by
      rintro (_|y) i
      · contradiction
      exact G.apex_link y)
    obtain ⟨z,_,k⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty G.apex.degree
    have b : G.apex.degree z < G.apex.order := by
      rw [G.apex.simple_degree (apex_simple s)]
      exact (G.apex.toSimpleGraph (apex_simple s)).degree_lt_card_verts _
    exact le_antisymm (k.trans_le (by omega)) (q.symm.trans_le
      (Finset.le_sup' G.apex.degree (Finset.mem_univ none)))
  obtain ⟨a,b,d,k,l,m⟩ := p.apex.two_nonadjacent (apex_simple s) (by rw [apex_order];omega) t
  rcases a with _|a <;> rcases b with _|b
  · contradiction
  · exact (k (G.apex_link b)).elim
  · exact (k (G.apex.adj_symm (G.apex_link a))).elim
  rw [apex_degree s] at l m
  exact ⟨a,b,fun h => d (congrArg some h),fun h => k ((G.apex_adj _ _).mpr h),by omega,by omega⟩

end Xu.UGraph
