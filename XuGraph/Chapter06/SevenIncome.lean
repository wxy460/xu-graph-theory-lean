import XuGraph.Chapter06.SevenRule

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Seven

theorem gets (s : U ⊆ G.near x) (q : ∀ y ∈ U, n ≤ send G y x) :
    U.card * n ≤ receive G x := by
  unfold receive
  calc
    _ = ∑ _ ∈ U, n := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ y ∈ U, send G y x := sum_le_sum q
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg s fun _ _ _ => Nat.zero_le _

omit [Fintype V] [DecidableEq V] in
theorem quota (F : V → ℕ) (q : ∀ y ∈ U, F y ≤ n) : ∑ y ∈ U, F y ≤ U.card * n := by
  refine (sum_le_sum q).trans ?_
  rw [sum_const,smul_eq_mul]

theorem receives_free (h : G.EdgeTight 7) (a : G.Adj x y)
    (t : G.degree x + G.degree y ≤ 9) (d : 6 ≤ G.degree x) :
    (G.exclusiveNear x y).card * (if G.degree x = 6 then 20 else 6) ≤ receive G x := by
  refine gets (fun _ m => mem_near.mpr (mem_exclusiveNear.mp m).2.1) ?_
  intro v m
  obtain ⟨n,p,q⟩ := mem_exclusiveNear.mp m
  obtain ⟨dv,j,l⟩ := h.tight_free a p t n q
  have z : (G.lightNear 7 v).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro w mw
    have e : w = x := mem_singleton.mp (j mw)
    have := (mem_lightNear.mp mw).2
    rw [e] at this
    omega
  rw [send,if_pos dv,if_pos z]
  by_cases e : G.degree x = 6
  · have one : G.lowNear 7 v = {x} :=
      Subset.antisymm (l (by omega)) (singleton_subset_iff.mpr
        (mem_lowNear.mpr ⟨G.adj_symm p,by omega⟩))
    simp [one,e]
  simp [e]

theorem zero_spend (d : G.degree x ≤ 4) : spend G x = 0 := by
  unfold spend
  refine sum_eq_zero fun y _ => ?_
  rw [send]
  split_ifs <;> omega

theorem from_top (a : G.Adj x y) (d : G.degree x ≤ 5) (dy : G.degree y = 7) :
    send G y x = share (G.lightNear 7 y).card (G.degree x) :=
  paid (mem_lightNear.mpr ⟨G.adj_symm a,by omega⟩) dy

theorem top_income (d : G.degree x ≤ 5)
    (l : ∀ m, 0 < m → n ≤ share m (G.degree x)) :
    (G.topNear 7 x).card * n ≤ receive G x := by
  refine gets (filter_subset _ _) ?_
  intro y p
  obtain ⟨a,t⟩ := mem_topNear.mp p
  rw [from_top a d t]
  exact l _ (card_pos.mpr ⟨x,mem_lightNear.mpr ⟨G.adj_symm a,by omega⟩⟩)

theorem sparse_income (d : G.degree x ≤ 5)
    (l : ∀ i, 0 < i → i ≤ m → n ≤ share i (G.degree x)) :
    (G.sparseTop 7 m x).card * n ≤ receive G x := by
  refine gets ((filter_subset _ _).trans (filter_subset _ _)) ?_
  intro y p
  obtain ⟨⟨a,t⟩,b⟩ := mem_sparseTop.mp p
  rw [from_top a d t]
  exact l _ (card_pos.mpr ⟨x,mem_lightNear.mpr ⟨G.adj_symm a,by omega⟩⟩) b

end Seven

end Xu.UGraph
