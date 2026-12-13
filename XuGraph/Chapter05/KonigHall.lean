import XuGraph.Chapter05.HallOn
import XuGraph.Chapter05.MatchingDegree

namespace Xu.UGraph.Sides
open Set
variable {V E : Type*} {G : UGraph V E} (B : G.Sides) {S Z : Set V} [Finite V]

theorem exchange_cover (z : G.MinimumCover Z) (m : S ⊆ Z) (a : S ⊆ B.X) :
    S.ncard ≤ (G.neighbors S \ Z).ncard := by
  let T := (Z \ S) ∪ (G.neighbors S \ Z)
  have b (e : E) : B.R e ∉ S := fun h => B.diff (a h) (B.right e) rfl
  have u (e : E) (h : B.R e ∈ Z) : B.R e ∈ T := .inl ⟨h,b e⟩
  have t : G.Hits T := by
    rw [B.hits_iff]
    intro e
    rcases B.hits_iff.mp z.1.2.2.2 e with q|q
    · by_cases l : B.L e ∈ S
      · right
        by_cases r : B.R e ∈ Z
        · exact u e r
        exact .inr ⟨B.neighbor a l ⟨e,B.ends _⟩,r⟩
      exact .inl (.inl ⟨q,l⟩)
    exact .inr (u e q)
  haveI := z.1.2.1
  have i := (z.2 T (t.cover B.no_loops)).trans (ncard_union_le _ _)
  have j := ncard_diff_add_ncard_of_subset m
  exact Nat.le_of_add_le_add_left (j.trans_le i)

include B in
theorem opposite_hall (z : G.MinimumCover Z) (m : S ⊆ Z) :
    S.ncard ≤ {y | ∃ x ∈ S, y ∉ Z ∧ G.Adj x y}.ncard := by
  let A := S ∩ B.X
  let C := S ∩ B.Y
  have w : S = A ∪ C := by
    refine Subset.antisymm (fun x h => ?_) (union_subset inter_subset_left inter_subset_left)
    exact (B.total x).elim (fun i => .inl ⟨h,i⟩) (fun i => .inr ⟨h,i⟩)
  have a : A.ncard ≤ (G.neighbors A \ Z).ncard :=
    B.exchange_cover z (inter_subset_left.trans m) inter_subset_right
  have c : C.ncard ≤ (G.neighbors C \ Z).ncard :=
    B.flip.exchange_cover z (inter_subset_left.trans m) inter_subset_right
  have d : Disjoint (G.neighbors A \ Z) (G.neighbors C \ Z) :=
    B.apart.symm.mono (diff_subset.trans (B.neighbors_Y inter_subset_right))
      (diff_subset.trans (B.flip.neighbors_Y inter_subset_right))
  have s (U : Set V) (j : U ⊆ S) : G.neighbors U \ Z ⊆ {y | ∃ x ∈ S, y ∉ Z ∧ G.Adj x y} := by
    rintro y ⟨⟨_,x,h,t⟩,p⟩
    exact ⟨x,j h,p,t⟩
  calc
    S.ncard ≤ A.ncard + C.ncard := (congrArg ncard w).trans_le (ncard_union_le _ _)
    _ ≤ _ := Nat.add_le_add a c
    _ = _ := (ncard_union_eq d).symm
    _ ≤ _ := ncard_le_ncard (union_subset (s A inter_subset_left) (s C inter_subset_left))

include B in
theorem match_cover (z : G.MinimumCover Z) :
    ∃ M, G.Matching M ∧ G.Saturates M Z ∧ M.ncard = Z.ncard ∧
      ∀ e ∈ M, ∃ x ∈ Z, ∃ y ∉ Z, G.ends e = s(x,y) := by
  obtain ⟨f,i,p⟩ := hall_on Z (fun x y => y ∉ Z ∧ G.Adj x y) (fun _ => B.opposite_hall z)
  obtain ⟨g,j,h,k,u⟩ := match_across f i p
  haveI := z.1.2.2.1.to_subtype
  refine ⟨range g,k.matching B.no_loops (range_nonempty _),u,
    (ncard_range_of_injective j).trans (Nat.card_coe_set_eq _),?_⟩
  rintro _ ⟨v,rfl⟩
  exact ⟨v.val,v.property,f v,(p v).1,h v⟩

include B in
theorem konig_via_hall [Finite E] : G.matchNumber = G.coverNumber := by
  cases isEmpty_or_nonempty E with
  | inl l => exact G.empty_numbers.1.trans G.empty_numbers.2.symm
  | inr l =>
    obtain ⟨Z,z⟩ := minimum_cover_exists B.no_loops
    obtain ⟨M,m,_,j,_⟩ := B.match_cover z
    exact (optimal_pair m z.1 j).1.number.trans (j.trans z.number.symm)

end Xu.UGraph.Sides
