import XuGraph.Chapter04.RealizationBounds

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) [Fintype V] [Fintype E] [DecidableEq V]
variable {S : Finset V} {x : V}

def crossAt (S : Finset V) (x : V) :=
  #{e ∈ univ.filter (fun i => D.tail i ∈ S ∧ D.head i ∉ S) | D.tail e = x}

theorem cross_total (S : Finset V) : ∑ x, D.crossAt S x = D.outSize S := by
  rw [D.out_fin]
  simp [crossAt,crossingCount,sum_card_fiberwise_eq_card_filter]

theorem cross_bound (s : D.Simple) (i : x ∈ S) :
    D.outDegree x + 1 ≤ S.card + D.crossAt S x := by
  rw [D.out_card s]
  let N := univ.filter (D.Arc x)
  let F := (univ.filter fun e => D.tail e ∈ S ∧ D.head e ∉ S).filter (fun e => D.tail e = x)
  have a : N.filter (· ∈ S) ⊆ S.erase x := by
    intro y m
    obtain ⟨j,u⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨(D.arc_distinct s (mem_filter.mp j).2).symm,u⟩
  have b : N.filter (· ∉ S) ⊆ F.image D.head := by
    intro y m
    obtain ⟨j,u⟩ := mem_filter.mp m
    obtain ⟨e,r⟩ := (mem_filter.mp j).2
    exact mem_image.mpr ⟨e,by simp [F,tail,head,r,i,u],congrArg Prod.snd r⟩
  have c := Nat.add_le_add (card_le_card a) ((card_le_card b).trans card_image_le)
  rw [card_filter_add_card_filter_not,card_erase_of_mem i] at c
  have := card_pos.mpr (show S.Nonempty from ⟨x,i⟩)
  change N.card + 1 ≤ S.card + F.card
  omega

theorem small_side (s : D.Simple) (n : S.Nonempty) (h : D.outSize S < D.minDegree) :
    D.minDegree < S.card := by
  by_contra! b
  obtain ⟨u,i⟩ := n
  have w : ∀ x ∈ (S : Set V), ∃ y ∉ (S : Set V), D.Arc x y := by
    intro x j
    have m := D.cross_bound s (show x ∈ S from j)
    have p : D.minDegree ≤ D.outDegree x := (D.min_lesser x).trans (min_le_left _ _)
    have r : 0 < D.crossAt S x := by omega
    obtain ⟨e,t⟩ := card_pos.mp r
    exact ⟨D.head e,(mem_filter.mp (mem_filter.mp t).1).2.2,e,Prod.ext (mem_filter.mp t).2 rfl⟩
  exact h.not_ge (((D.min_lesser u).trans (min_le_left _ _)).trans (D.exits_bound s i w))

def loadAt (S : Finset V) (x : V) := 2 * D.crossAt S x + D.reverse.crossAt Sᶜ x

theorem load_total (S : Finset V) : ∑ x, D.loadAt S x = 3 * D.outSize S := by
  unfold loadAt
  rw [sum_add_distrib,← mul_sum,D.cross_total,D.reverse.cross_total,coe_compl,D.reverse_out,
    D.complement_in]
  omega

theorem load_pair (s : D.Simple) (w : S.card ≤ Sᶜ.card)
    (u v : V) (h : D.order < D.lesser u + D.lesser v) :
    3 * ((if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0)) ≤ D.loadAt S u + D.loadAt S v := by
  have t : S.card + Sᶜ.card = D.order := by
    rw [card_compl,order,Nat.add_sub_of_le (card_le_univ S)]
  have a (x : V) (i : x ∈ S) : D.lesser x + 1 ≤ S.card + D.crossAt S x :=
    (Nat.add_le_add_right (min_le_left _ _) _).trans (D.cross_bound s i)
  have b (x : V) (i : x ∉ S) : D.lesser x + 1 ≤ Sᶜ.card + D.reverse.crossAt Sᶜ x :=
    (Nat.add_le_add_right (min_le_right _ _) _).trans
      (D.reverse.cross_bound (D.reverse_simple s) (mem_compl.mpr i))
  unfold loadAt
  by_cases i : u ∈ S
  · rw [if_pos i]
    have p := a u i
    by_cases j : v ∈ S
    · rw [if_pos j]
      have := a v j
      omega
    rw [if_neg j]
    have := b v j
    omega
  rw [if_neg i]
  have p := b u i
  by_cases j : v ∈ S
  · rw [if_pos j]
    have := a v j
    omega
  rw [if_neg j]
  omega

theorem matched_bound (s : D.Simple) (w : S.card ≤ Sᶜ.card)
    (f : Fin (D.order/2) × Bool ↪ V)
    (h : ∀ i, D.order < D.lesser (f (i,true)) + D.lesser (f (i,false))) :
    S.card ≤ D.outSize S + 1 := by
  let A := univ.image f
  have total : 3 * (A.filter (· ∈ S)).card ≤ ∑ x ∈ A, D.loadAt S x := by
    rw [card_filter]
    unfold A
    rw [sum_image f.injective.injOn,sum_image f.injective.injOn,
      Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
    apply sum_le_sum
    intro i _
    rw [Fintype.sum_bool,Fintype.sum_bool]
    exact D.load_pair s w _ _ (h i)
  have d : ∑ x ∈ A, D.loadAt S x ≤ ∑ x, D.loadAt S x :=
    sum_le_sum_of_subset (subset_univ A)
  rw [D.load_total] at d
  have a : S ⊆ A.filter (· ∈ S) ∪ Aᶜ := by
    intro x i
    by_cases t : x ∈ A <;> simp [t,i]
  have p := (card_le_card a).trans (card_union_le _ _)
  have c : A.card = D.order / 2 * 2 := by
    simp [A,card_image_of_injective _ f.injective]
  rw [card_compl,c] at p
  unfold order at p
  omega

theorem matched_cut (s : D.Simple)
    (f : Fin (D.order/2) × Bool ↪ V)
    (h : ∀ i, D.order < D.lesser (f (i,true)) + D.lesser (f (i,false)))
    (n : S.Nonempty) (w : S.card ≤ Sᶜ.card) : D.minDegree ≤ D.outSize S := by
  by_contra! a
  have := D.matched_bound s w f h
  have := D.small_side s n a
  omega

theorem matched_degree (s : D.Simple)
    (f : Fin (D.order/2) × Bool ↪ V)
    (h : ∀ i, D.order < D.lesser (f (i,true)) + D.lesser (f (i,false))) :
    D.edgeConnectivity = D.minDegree := by
  refine le_antisymm D.edge_minDegree ?_
  cases subsingleton_or_nontrivial V with
  | inl a =>
    have b : D.order ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr a
    have c := D.simple_min_le s
    omega
  | inr a =>
    apply D.k_edge_iff.mpr
    intro T i j
    let S := T.toFinset
    have e : (S : Set V) = T := Set.coe_toFinset _
    rw [← e] at i j ⊢
    rcases le_total S.card Sᶜ.card with m|m
    · exact D.matched_cut s f h (coe_nonempty.mp i) m
    have t (x : V) : D.reverse.lesser x = D.lesser x :=
      min_comm (D.inDegree x) (D.outDegree x)
    have p := D.reverse.matched_cut (D.reverse_simple s) (S := Sᶜ) f
      (fun u => by rw [t,t];exact h u) (by rw [← coe_nonempty,coe_compl];exact j)
      (by rwa [compl_compl])
    rw [coe_compl,D.reverse_out,D.complement_in,
      show D.reverse.minDegree = D.minDegree from min_comm D.minIn D.minOut] at p
    exact p

end Xu.DGraph
