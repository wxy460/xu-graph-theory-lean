import XuGraph.Chapter04.QuotaRounding
import XuGraph.Chapter04.SmallConnectivity

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] (G : UGraph V E) {k : ℕ}

theorem internal_mono {S T : Finset V} (h : S ⊆ T) : G.internalEdges S ⊆ G.internalEdges T := by
  intro e i
  simp only [internalEdges,mem_filter,mem_univ,true_and] at i ⊢
  exact fun x j => h (i x j)

theorem internal_void : G.internalEdges ∅ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e
  obtain ⟨⟨u,v⟩,a⟩ := Sym2.mk_surjective (G.ends e)
  rw [G.internal_ends (x := u) (y := v) _ a.symm]
  simp

theorem internal_supermodular [DecidableEq V] (S T : Finset V) :
    (G.internalEdges S).card + (G.internalEdges T).card ≤
    (G.internalEdges (S ∩ T)).card + (G.internalEdges (S ∪ T)).card := by
  have i : G.internalEdges S ∩ G.internalEdges T ⊆ G.internalEdges (S ∩ T) := by
    intro e h
    simp only [internalEdges,mem_inter,mem_filter,mem_univ,true_and] at h ⊢
    exact fun x a => ⟨h.1 x a,h.2 x a⟩
  have u := union_subset (G.internal_mono (subset_union_left (s₁ := S) (s₂ := T)))
    (G.internal_mono subset_union_right)
  rw [← card_inter_add_card_union]
  exact Nat.add_le_add (card_le_card i) (card_le_card u)

noncomputable def tailQuota (k : ℕ) (S : Finset V) := (G.internalEdges S).card + k

variable [Fintype V] [DecidableEq V]

theorem quota_crossing (k : ℕ) : Quota.Crossing (G.tailQuota k) := by
  intro S T _ _
  have h := G.internal_supermodular S T
  unfold tailQuota
  omega

theorem degree_feasible (h : G.KEdgeConnected (2*k)) :
    Quota.Feasible (G.tailQuota k) G.size G.degree := by
  refine ⟨G.handshaking,fun S i j => ?_⟩
  have b := le_trans h (G.edge_le (S := S) i (by obtain ⟨x,l⟩ := j;exact ⟨x,mem_compl.mp l⟩))
  rw [G.cut_degree_sum]
  unfold tailQuota
  omega

theorem quota_exists (h : G.KEdgeConnected (2*k)) :
    ∃ w : V → ℕ, (∑ x, w x) = G.size ∧
      (∀ S, (G.internalEdges S).card ≤ ∑ v ∈ S, w v) ∧
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (G.internalEdges S).card + k ≤ ∑ v ∈ S, w v := by
  obtain ⟨w,t,r⟩ := Quota.integral (G.quota_crossing k) (G.degree_feasible h)
  refine ⟨w,t,fun S => ?_,r⟩
  by_cases i : S.Nonempty
  · by_cases j : Sᶜ.Nonempty
    · exact le_trans (Nat.le_add_right _ _) (r S i j)
    have l : S = univ := by
      ext v
      simp only [mem_univ,iff_true]
      by_contra n
      exact j ⟨v,mem_compl.mpr n⟩
    rw [l,t]
    exact card_le_univ _
  rw [not_nonempty_iff_eq_empty.mp i,G.internal_void,card_empty]
  exact Nat.zero_le _

end Xu.UGraph
