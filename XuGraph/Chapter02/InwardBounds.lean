import XuGraph.Chapter02.InwardPaths

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {F : Finset E} {r : V}

theorem inward_from_rank [Fintype V] (rank : V → ℕ) (n : F.card + 1 = D.order)
    (h : ∀ v, v ≠ r → ∃ e ∈ F, D.tail e = v ∧ rank (D.head e) < rank v) :
    D.SpanningInTree r F := by
  let H := D.onEdges F
  have reach (x : V) : H.Reaches x r := by
    induction x using WellFounded.induction (measure rank).wf with
    | h v ih =>
      by_cases a : v = r
      · subst v; exact .refl
      obtain ⟨e,m,b,l⟩ := h v a
      subst v
      exact Relation.ReflTransGen.head ⟨⟨e,m⟩,rfl⟩ (ih (D.head e) l)
  have toRoot (x) : H.related.r x r :=
    Relation.ReflTransGen.mono (r := H.Arc) (p := H.Adj) (fun _ _ a => Or.inl a) (reach x)
  have c : H.Connected := fun x y => H.related.trans (toRoot x) (H.related.symm (toRoot y))
  refine ⟨H.underlying.tree_size.mpr ⟨H.connected_underlying.mp c,?_⟩,reach⟩
  rw [UGraph.size,Fintype.card_coe]
  exact n

theorem inward_leaves (h : D.SpanningInTree r F) (S : Set V) (z : r ∉ S) (m : S.Nonempty) :
    ∃ e ∈ F, D.Leaves S e := by
  obtain ⟨v,t⟩ := m
  obtain ⟨e,a⟩ := ((D.onEdges F).reach_iff_cut v r).mp (h.2 v) S t z
  exact ⟨e,e.property,a⟩

variable [Fintype V] [DecidableEq V]

theorem inward_bound (w : E → ℕ) (p : V → ℕ) (S : Finset V) (b : ℕ)
    (root : p r = 0) (z : r ∉ S) (m : S.Nonempty)
    (price : ∀ e, p (D.tail e) + (if D.tail e ∈ S ∧ D.head e ∉ S then b else 0) ≤ w e)
    (t : D.SpanningInTree r F) : (∑ v, p v) + b ≤ F.sum w := by
  let extra (a : E) := if D.tail a ∈ S ∧ D.head a ∉ S then b else 0
  have base : ∑ v, p v ≤ ∑ e ∈ F, p (D.tail e) := by
    calc
      _ ≤ ∑ v, ∑ e ∈ F, (if D.tail e = v then p v else 0) := by
        apply sum_le_sum
        intro v _
        by_cases l : v = r
        · rw [l,root];exact Nat.zero_le _
        obtain ⟨e,a,q⟩ := D.inward_leaves t {v} (show r ∉ ({v} : Set V) from Ne.symm l) ⟨v,rfl⟩
        have eq : D.tail e = v := q.1
        exact (if_pos eq : (if D.tail e = v then p v else 0) = p v).ge.trans
          (single_le_sum (f := fun f => if D.tail f = v then p v else 0)
            (fun _ _ => Nat.zero_le _) a)
      _ = _ := by rw [sum_comm];simp
  obtain ⟨e,a,q⟩ := D.inward_leaves t S z m
  have h : b ≤ F.sum extra := by
    have eq : extra e = b := if_pos q
    exact eq.ge.trans (single_le_sum (f := extra) (fun _ _ => Nat.zero_le _) a)
  exact (Nat.add_le_add base h).trans (by
    rw [← sum_add_distrib]
    exact sum_le_sum fun e _ => price e)

end Xu.DGraph
