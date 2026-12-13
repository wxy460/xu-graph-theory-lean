import XuGraph.Chapter07.OrbitExceptions

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph
variable [Fintype V] [Fintype E] [DecidableEq V]

theorem bipartite_half (s : G.Simple) (r : G.Regular k) (h : G.order ≤ 2*k)
    (b : G.Bipartite) : G.VertexTransitive := by
  obtain ⟨c,p⟩ := b
  haveI : Nonempty V := G.vertices
  unfold order at h
  have pos := Fintype.card_pos (α := V)
  have e := G.regular_parts p (show 0 < k by omega) r
  have d := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun i => c i = true)
  simp only [Bool.not_eq_true,card_univ] at d
  have f (x y) : G.Adj x y ↔ c x ≠ c y := by
    have a : ({z | G.Adj x z} : Finset V) = ({z | c x ≠ c z} : Finset V) := by
      apply eq_of_subset_of_card_le
      · intro z m
        exact mem_filter.mpr ⟨mem_univ _,p.2 _ _ (mem_filter.mp m).2⟩
      change _ ≤ countRow G.Adj x
      rw [← degree_eq_row s,r x]
      cases c x <;> simp only [ne_eq,Bool.false_eq,Bool.true_eq,Bool.not_eq_true,Bool.not_eq_false] <;> omega
    have t := Finset.ext_iff.mp a y
    simpa using t
  let A := {x // c x = true}
  let B := {x // ¬c x = true}
  haveI : Nonempty A := by obtain ⟨x,m⟩ := p.1 true;exact ⟨⟨x,m⟩⟩
  let j : A ≃ B := Fintype.equivOfCardEq (by
    unfold A B
    simp only [Fintype.card_subtype,Bool.not_eq_true]
    exact e)
  let g := (Equiv.sumCongr (Equiv.refl A) j).trans (Equiv.sumCompl (fun x => c x = true))
  have left (x : A) : c (g (.inl x)) = true := x.property
  have right (y : A) : c (g (.inr y)) = false := Bool.eq_false_iff.mpr (j y).property
  apply (biclique_symmetric A).1.via g
  rintro (x|x) (y|y) <;> rw [f] <;> simp [left,right,Adj,biclique,completeBipartite]

theorem EdgeTransitive.half (s : G.Simple) (t : G.EdgeTransitive) (r : G.Regular k)
    (h : G.order ≤ 2*k) : G.VertexTransitive := by
  by_cases e : k = 0
  · exact regular_zero_transitive s (e ▸ r)
  exact (t.alternative (regular_no_bare s r (Nat.pos_of_ne_zero e))).elim id
    fun b => bipartite_half s r h b.2

theorem Semisymmetric.strict (s : G.Simple) (t : G.Semisymmetric) (r : G.Regular k) :
    2*k < G.order := lt_of_not_ge fun a => t.2.2 (t.2.1.half s r a)

end UGraph

end
end Xu
