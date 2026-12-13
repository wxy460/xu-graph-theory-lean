import XuGraph.Chapter05.DominationProduct

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}
    {S : Set (V × W)} {A : Set V} {f : V → V}

namespace ProductDomination

def column (S : Set (V × W)) (f : V → V) (a : V) :=
  Prod.snd '' {p ∈ S | f p.1 = a}

def missing (H : UGraph W F) (S : Set (V × W)) (f : V → V) (a : V) :=
  {y | ∀ z ∈ column S f a, y ≠ z ∧ ¬ H.Adj y z}

def row (S : Set (V × W)) (y : W) := Prod.fst '' {p ∈ S | p.2 = y}

theorem fill (H : UGraph W F) (S : Set (V × W)) (f : V → V) (a : V) :
    H.Dominating (column S f a ∪ missing H S f a) := by
  refine dominating_iff.mpr fun y => ?_
  by_cases t : y ∈ missing H S f a
  · exact ⟨_,.inr t,.inl rfl⟩
  change ¬∀ z ∈ column S f a, y ≠ z ∧ ¬H.Adj y z at t
  obtain ⟨z,k,m⟩ := not_forall.mp t |>.imp (fun _ n => Classical.not_imp.mp n)
  exact ⟨z,.inl k,by tauto⟩

theorem replace (h : (G.cartesian H).Dominating S)
    (c : ∀ x, f x ∈ A ∧ (x = f x ∨ G.Adj x (f x))) (y : W) :
    G.Dominating ((A \ {a | y ∈ missing H S f a}) ∪ row S y) := by
  refine dominating_iff.mpr fun x => ?_
  by_cases t : y ∈ missing H S f (f x)
  · obtain ⟨⟨u,v⟩,m,z⟩ := dominating_iff.mp h (x,y)
    have w (g : x = u) : y ≠ v ∧ ¬ H.Adj y v :=
      t v ⟨(u,v),⟨m,congrArg f g.symm⟩,rfl⟩
    rcases z with z|z
    · exact ((w (congrArg Prod.fst z)).1 (congrArg Prod.snd z)).elim
    rcases (G.cartesian_adj H _ _).mp z with ⟨i,j⟩|⟨i,j⟩
    · exact ⟨u,.inr ⟨(u,v),⟨m,j.symm⟩,rfl⟩,.inr i⟩
    exact ((w i).2 j).elim
  exact ⟨_,.inl ⟨(c x).1,t⟩,(c x).2⟩

variable [Fintype V] [Fintype W]

theorem column_count (H : UGraph W F) (S : Set (V × W)) (f : V → V) (a : V) :
    H.dominationNumber ≤ (S.toFinset.filter (fun p => f p.1 = a)).card +
      (Finset.univ.filter (fun y => y ∈ missing H S f a)).card := by
  have t := (fill H S f a).bound.trans (ncard_union_le _ _)
  refine t.trans (Nat.add_le_add ?_ ?_)
  · refine (ncard_image_le (Set.toFinite _)).trans ?_
    rw [ncard_eq_toFinset_card']
    exact Finset.card_le_card (by intro p;simp)
  rw [ncard_eq_toFinset_card']
  exact Finset.card_le_card (by simp)

theorem row_count (h : (G.cartesian H).Dominating S) (e : A.ncard = G.dominationNumber)
    (c : ∀ x, f x ∈ A ∧ (x = f x ∨ G.Adj x (f x))) (y : W) :
    (A.toFinset.filter (fun a => y ∈ missing H S f a)).card ≤
      (S.toFinset.filter (fun p => p.2 = y)).card := by
  have m := (replace h c y).bound.trans (ncard_union_le _ _)
  have n := ncard_inter_add_ncard_diff_eq_ncard A {a | y ∈ missing H S f a}
  have r : (row S y).ncard ≤ (S.toFinset.filter fun p => p.2 = y).card := by
    refine (ncard_image_le (Set.toFinite _)).trans ?_
    rw [ncard_eq_toFinset_card']
    exact Finset.card_le_card (by intro p;simp)
  have i : A.toFinset.filter (fun a => y ∈ missing H S f a) =
      (A ∩ {a | y ∈ missing H S f a}).toFinset := by ext;simp
  rw [i,← ncard_eq_toFinset_card']
  omega

theorem twice (h : (G.cartesian H).Dominating S) (e : A.ncard = G.dominationNumber)
    (c : ∀ x, f x ∈ A ∧ (x = f x ∨ G.Adj x (f x))) :
    G.dominationNumber * H.dominationNumber ≤ 2*S.ncard := by
  have m := Finset.sum_le_sum (s := A.toFinset) (fun a _ => column_count H S f a)
  have r := Finset.sum_le_sum (s := Finset.univ) (fun y _ => row_count h e c y)
  rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card',e,Finset.sum_add_distrib,
    Finset.sum_card_fiberwise_eq_card_filter S.toFinset A.toFinset (fun p => f p.1)] at m
  rw [Finset.sum_card_fiberwise_eq_card_filter S.toFinset Finset.univ Prod.snd] at r
  have flip : (∑ x ∈ A.toFinset, (Finset.univ.filter (fun y => y ∈ missing H S f x)).card) =
      ∑ y, (A.toFinset.filter (fun a => y ∈ missing H S f a)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [flip] at m
  have a := Finset.card_filter_le S.toFinset (fun p => f p.1 ∈ A.toFinset)
  have b := Finset.card_filter_le S.toFinset (fun p => p.2 ∈ (Finset.univ : Finset W))
  rw [ncard_eq_toFinset_card' S]
  omega

end ProductDomination

theorem half_vizing [Finite V] [Finite W] (G : UGraph V E) (H : UGraph W F) :
    G.dominationNumber * H.dominationNumber ≤ 2*(G.cartesian H).dominationNumber := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  obtain ⟨A,t,c⟩ := G.dominates_min
  obtain ⟨S,h,w⟩ := (G.cartesian H).dominates_min
  choose f m r using dominating_iff.mp t
  rw [← w]
  exact ProductDomination.twice h c (f := f) fun x => ⟨m x,r x⟩

end
end Xu.UGraph
