import XuGraph.Chapter07.TransitiveStructure

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

def SymmetricGraph (G : UGraph V E) : Prop := G.VertexTransitive ∧ G.EdgeTransitive

def Semisymmetric (G : UGraph V E) [Fintype E] [DecidableEq V] : Prop :=
  (∃ d, G.Regular d) ∧ G.EdgeTransitive ∧ ¬G.VertexTransitive

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem EdgeTransitive.nonregular (s : G.Simple) (t : G.EdgeTransitive)
    (h : ∀ x, ¬G.Bare x) (r : ¬∃ d, G.Regular d) :
    G.Bipartite ∧ ¬G.VertexTransitive := by
  obtain ⟨x⟩ := G.vertices
  have n : ¬G.VertexTransitive := fun a => r ⟨_,vertex_regular s a x⟩
  exact ⟨((t.alternative h).resolve_left n).2,n⟩

theorem regular_no_bare (s : G.Simple) (r : G.Regular k) (p : 0 < k) :
    ∀ x, ¬G.Bare x := by
  intro x h
  have a : 0 < countRow G.Adj x := by rw [← degree_eq_row s,r x];exact p
  obtain ⟨y,m⟩ := card_pos.mp a
  obtain ⟨e,t⟩ := (mem_filter.mp m).2
  exact h e (by simp [Inc,t])

theorem regular_zero_transitive (s : G.Simple) (r : G.Regular 0) : G.VertexTransitive := by
  have a (x y) : ¬G.Adj x y := by
    intro t
    have p : 0 < countRow G.Adj x := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,t⟩⟩
    rw [← degree_eq_row s,r x] at p
    exact (Nat.ne_of_gt p) rfl
  exact fun x y => ⟨⟨Equiv.swap x y,fun _ _ => iff_of_false (a _ _) (a _ _)⟩,
    Equiv.swap_apply_left x y⟩

theorem bipartite_order (b : G.Bipartite) (h : G.Regular k) (p : 0 < k) :
    Even G.order := by
  obtain ⟨c,e⟩ := b
  have d := G.regular_parts e p h
  have a := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => c x = true)
  simp only [Bool.not_eq_true,card_univ] at a
  exact ⟨_,(a.symm.trans (congrArg (· + #{x | c x = false}) d))⟩

theorem bipartite_degree_le (s : G.Simple) (b : G.Bipartite) (r : G.Regular k) :
    2*k ≤ G.order := by
  obtain ⟨f,h,g⟩ := b
  have d (c : Bool) : k ≤ #{x | f x = c} := by
    obtain ⟨u,e⟩ := h (!c)
    rw [← r u,degree_eq_row s]
    apply card_le_card
    intro v mv
    have n := g u v (mem_filter.mp mv).2
    rw [e] at n
    exact mem_filter.mpr ⟨mem_univ _,by cases c <;> cases l : f v <;> simp_all⟩
  have a := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => f x = true)
  simp only [Bool.not_eq_true,card_univ] at a
  exact (two_mul k).le.trans ((Nat.add_le_add (d true) (d false)).trans a.le)

theorem EdgeTransitive.odd (s : G.Simple) (t : G.EdgeTransitive) (r : G.Regular k)
    (o : Odd G.order) : G.VertexTransitive := by
  by_cases p : k = 0
  · subst k;exact regular_zero_transitive s r
  have b := Nat.pos_of_ne_zero p
  exact (t.alternative (regular_no_bare s r b)).resolve_right
    fun h => (Nat.not_even_iff_odd.mpr o) (bipartite_order h.2 r b)

theorem EdgeTransitive.dense (s : G.Simple) (t : G.EdgeTransitive) (r : G.Regular k)
    (o : G.order < 2*k) : G.VertexTransitive ∧ ¬G.Bipartite := by
  have p : 0 < k := by omega
  have a : ¬G.Bipartite := fun b => o.not_ge (bipartite_degree_le s b r)
  exact ⟨(t.alternative (regular_no_bare s r p)).resolve_right (fun h => a h.2),a⟩

theorem Semisymmetric.even_sparse (s : G.Simple) (t : G.Semisymmetric) :
    BiTransitive G.Adj ∧ G.Bipartite ∧ Even G.order ∧
      ∀ d, G.Regular d → 0 < d ∧ 2*d ≤ G.order := by
  have p (d) (r : G.Regular d) : 0 < d := Nat.pos_of_ne_zero fun e =>
    t.2.2 (regular_zero_transitive s (e ▸ r))
  obtain ⟨d,r⟩ := t.1
  obtain ⟨v,b⟩ := (t.2.1.alternative (regular_no_bare s r (p d r))).resolve_left t.2.2
  exact ⟨v,b,bipartite_order b r (p d r),fun i a => ⟨p i a,bipartite_degree_le s b a⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem complete_transitive (c : G.Complete) : G.SymmetricGraph := by
  have h : G.pointGroup = ⊤ :=
    (full_group_iff _ (G.toSimpleGraph c.1).loopless.irrefl).mpr (.inl c.2)
  refine ⟨fun x y => ⟨⟨Equiv.swap x y,?_⟩,Equiv.swap_apply_left x y⟩,complete_edge_transitive c⟩
  change Equiv.swap x y ∈ G.pointGroup
  rw [h]
  exact Subgroup.mem_top _

end UGraph

end
end Xu
