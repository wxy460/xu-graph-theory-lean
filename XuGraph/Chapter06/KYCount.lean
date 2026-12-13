import XuGraph.Chapter06.KYLow

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

theorem cross (G : SimpleGraph V) (L H : Finset V) :
    ∑ x ∈ L, #(hood G H x) = ∑ y ∈ H, #(hood G L y) := by
  simp only [hood,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show G.Adj x y ↔ G.Adj y x from ⟨fun a => a.symm,fun a => a.symm⟩]

theorem Failure.count (b : Failure G S) : 10 * #S ≤ 3 * #(pairs G S) := by
  let L := S.filter fun v => #(hood G S v) = 3
  let H := S \ L
  have ll : L ⊆ S := filter_subset _ _
  have h : #H + #L = #S := card_sdiff_add_card_eq_card ll
  have m : #H * 4 ≤ ∑ y ∈ H, #(hood G S y) := by
    rw [← sum_const_nat (f := fun _ : V => (4 : ℕ)) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y i
    obtain ⟨j,z⟩ := mem_sdiff.mp i
    have := b.min j
    have ne : #(hood G S y) ≠ 3 := fun e => z (mem_filter.mpr ⟨j,e⟩)
    omega
  have n : #L * 2 ≤ ∑ y ∈ H, #(hood G S y) := by
    calc
      _ ≤ ∑ x ∈ L, #(hood G H x) := by
        rw [← sum_const_nat (f := fun _ : V => (2 : ℕ)) (fun _ _ => rfl)]
        apply sum_le_sum
        intro x i
        obtain ⟨j,k⟩ := mem_filter.mp i
        have one : #(hood G L x) ≤ 1 := by
          apply card_le_one.mpr
          intro u a v c
          obtain ⟨r,e⟩ := in_hood.mp a
          obtain ⟨t,g⟩ := in_hood.mp c
          exact b.low j k (in_hood.mpr ⟨ll r,e⟩) (in_hood.mpr ⟨ll t,g⟩)
            (mem_filter.mp r).2 (mem_filter.mp t).2
        have eq : hood G S x \ hood G L x = hood G H x := by
          ext w
          simp only [in_hood,mem_sdiff,H]
          tauto
        have q : hood G L x ⊆ hood G S x := filter_subset_filter _ ll
        have t := card_sdiff_add_card_eq_card q
        rw [eq] at t
        omega
      _ = ∑ y ∈ H, #(hood G L y) := cross G L H
      _ ≤ _ := sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ ll)
  have eq : (∑ y ∈ H, #(hood G S y)) + #L * 3 = #(pairs G S) := by
    rw [deg_sum,← sum_sdiff ll, sum_const_nat (s := L) (m := 3) (fun _ i => (mem_filter.mp i).2)]
  omega

theorem Failure.impossible (b : Failure G S) : False := by
  have i := b.order
  have t := b.sparse S (Subset.refl _) (card_pos.mp (by omega))
  have := b.count
  unfold pot at t
  omega

theorem dense_below (n : ℕ) :
    ∀ (G : SimpleGraph V) (S : Finset V), #S < n → ¬ Paint G S →
      ∃ T ⊆ S, ¬ Paint G T ∧ pot G T ≤ 4 := by
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro G S k z
    by_cases p : ∀ R ⊂ S, Paint G R
    · refine ⟨S,Subset.refl _,z,le_of_not_gt fun h => ?_⟩
      exact Failure.impossible ⟨h,z,fun {_} t => p _ t,fun {H T} t => ih H T (by omega)⟩
    push Not at p
    obtain ⟨R,r,m⟩ := p
    obtain ⟨T,t,u,d⟩ := ih G R (by have := card_lt_card r; omega) m
    exact ⟨T,t.trans r.1,u,d⟩

theorem dense (n : ¬ Paint G S) : ∃ T ⊆ S, ¬ Paint G T ∧ pot G T ≤ 4 :=
  dense_below (#S+1) G S (by omega) n

theorem Sparse.paint (s : Sparse G S) : Paint G S := by
  by_contra n
  obtain ⟨T,t,k,r⟩ := dense n
  exact (s T t (occupied k)).not_ge r

theorem critical (n : ¬ Paint G S) (h : ∀ T ⊂ S, Paint G T) : pot G S ≤ 4 := by
  obtain ⟨T,t,k,r⟩ := dense n
  by_cases p : T = S
  · exact p ▸ r
  exact (k (h _ (ssubset_of_subset_of_ne t p))).elim

end
end Xu.KY
