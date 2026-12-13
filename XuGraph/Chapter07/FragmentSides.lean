import XuGraph.Chapter07.Fragments

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

def fringe (D : DGraph V E) [Fintype V] (A : Finset V) :=
  univ.filter (fun y => y ∉ A ∧ ∃ x ∈ A, D.Arc x y)

def exterior (D : DGraph V E) [Fintype V] (A : Finset V) := (A ∪ D.fringe A)ᶜ

theorem mem_fringe : y ∈ D.fringe A ↔ y ∉ A ∧ ∃ x ∈ A, D.Arc x y := by
  simp only [fringe,mem_filter,mem_univ,true_and]

theorem coe_fringe (D : DGraph V E) (A : Finset V) :
    (D.fringe A : Set V) = D.outNeighbors A := by
  ext y
  rw [mem_coe,mem_fringe]
  constructor
  · rintro ⟨m,x,i,e,h⟩
    refine ⟨e,⟨?_,?_⟩,?_⟩
    · simpa only [tail,h,mem_coe] using i
    · simpa only [head,h,mem_coe] using m
    · exact congrArg Prod.snd h
  rintro ⟨e,⟨i,j⟩,rfl⟩
  exact ⟨j,D.tail e,i,e,rfl⟩

theorem coe_negative_fringe (D : DGraph V E) (A : Finset V) :
    (D.reverse.fringe A : Set V) = D.inNeighbors A := by
  rw [coe_fringe,outNeighbors,show D.reverse.outCut A = D.inCut A from Set.ext fun _ => and_comm]
  rfl

theorem mem_exterior : y ∈ D.exterior A ↔ y ∉ A ∧ ∀ x ∈ A, ¬D.Arc x y := by
  simp only [exterior,mem_compl,mem_union,mem_fringe]
  by_cases j : y ∈ A <;> simp [j]

theorem gap_exterior (g : Chain.Gap D.step A B) : B ⊆ D.exterior A :=
  fun y j => mem_exterior.mpr ⟨fun i => disjoint_left.mp g.disjoint i j,fun x i => g.missing x i y j⟩

theorem exterior_gap (i : A.Nonempty) (j : (D.exterior A).Nonempty) :
    Chain.Gap D.step A (D.exterior A) :=
  ⟨i,j,disjoint_left.mpr fun _ u v => (mem_exterior.mp v).1 u,
    fun x m _ l => (mem_exterior.mp l).2 x m⟩

theorem KSides.exterior_eq (g : D.KSides A B) : D.exterior A = B := by
  have l := gap_exterior g.toGap
  have b := (exterior_gap g.left (g.right.mono l)).bound
  change _ + _ + D.vertexConnectivity ≤ D.order at b
  have := g.size
  exact (eq_of_subset_of_card_le l (by omega)).symm

theorem fringe_disjoint (D : DGraph V E) (A : Finset V) : Disjoint A (D.fringe A) :=
  disjoint_left.mpr fun _ i j => (mem_fringe.mp j).1 i

theorem exterior_pair (D : DGraph V E) (A : Finset V) :
    A ∪ D.exterior A = (D.fringe A)ᶜ := by
  ext v
  by_cases i : v ∈ A
  · simp [i,show v ∉ D.fringe A from disjoint_left.mp (D.fringe_disjoint A) i]
  simp [exterior,i]

theorem KSides.pair (g : D.KSides A B) : A ∪ B = (D.fringe A)ᶜ := by
  rw [← g.exterior_eq,exterior_pair]

theorem KSides.card (g : D.KSides A B) : (D.fringe A).card = D.vertexConnectivity := by
  have t := congrArg Finset.card g.pair
  rw [card_union_of_disjoint g.disjoint,card_compl] at t
  have w := card_le_univ (D.fringe A)
  have s := g.size
  unfold order at s
  omega

theorem gap_separates (g : Chain.Gap D.step A B) (c : A ∪ B = Sᶜ) (i : x ∈ A) (j : y ∈ B) :
    Chain.Separator D.step x y S := by
  have a : x ∉ S := mem_compl.mp (c ▸ (mem_union.mpr (Or.inl i) : x ∈ A ∪ B))
  have b : y ∉ S := mem_compl.mp (c ▸ (mem_union.mpr (Or.inr j) : y ∈ A ∪ B))
  refine (Chain.separator_iff a b).mpr fun r => ?_
  suffices ∀ z, Chain.Avoiding D.step S x z → z ∈ A from disjoint_left.mp g.disjoint (this y r) j
  intro z t
  induction t with
  | refl => exact i
  | @tail u v _ l ih =>
    have h : v ∈ Sᶜ := mem_compl.mpr l.2.1
    rw [← c,mem_union] at h
    exact h.resolve_right (fun m => g.missing _ ih _ m l.2.2)

theorem KSides.separator (g : D.KSides A B) : D.KSeparator (D.fringe A) := by
  obtain ⟨x,i⟩ := g.left
  obtain ⟨y,j⟩ := g.right
  exact ⟨⟨g.strong,x,y,gap_separates g.toGap g.pair i j⟩,g.card⟩

theorem separator_sides (g : Chain.Separator D.step x y S) (h : D.Strong)
    (l : S.card = D.vertexConnectivity) :
    ∃ A B, D.KSides A B ∧ x ∈ A ∧ y ∈ B ∧ A ∪ B = Sᶜ := by
  let A := Sᶜ.filter (Chain.Avoiding D.step S x)
  let B := Sᶜ \ A
  have d : Disjoint A B := disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u
  have i : x ∈ A := mem_filter.mpr ⟨mem_compl.mpr g.1,.refl⟩
  have j : y ∈ B := mem_sdiff.mpr ⟨mem_compl.mpr g.2.1,
    fun t => (Chain.separator_iff g.1 g.2.1).mp g (mem_filter.mp t).2⟩
  have b : A ∪ B = Sᶜ := union_sdiff_of_subset (filter_subset _ _)
  refine ⟨A,B,⟨⟨⟨x,i⟩,⟨y,j⟩,d,?_⟩,h,?_⟩,i,j,b⟩
  · intro a t u v p
    obtain ⟨m,n⟩ := mem_filter.mp t
    obtain ⟨w,z⟩ := mem_sdiff.mp v
    exact z (mem_filter.mpr ⟨w,n.tail ⟨mem_compl.mp m,mem_compl.mp w,p⟩⟩)
  rw [← card_union_of_disjoint d,b,card_compl,← l,Nat.sub_add_cancel (card_le_univ S)]
  rfl

theorem KSeparator.sides (g : D.KSeparator S) : ∃ A B, D.KSides A B ∧ A ∪ B = Sᶜ := by
  obtain ⟨⟨h,x,y,s⟩,l⟩ := g
  obtain ⟨A,B,t,_,_,b⟩ := separator_sides s h l
  exact ⟨A,B,t,b⟩

theorem positive_iff : D.PositiveFragment A ↔
    A.Nonempty ∧ D.KSeparator (D.fringe A) ∧ (D.exterior A).Nonempty := by
  constructor
  · rintro ⟨B,g⟩
    exact ⟨g.left,g.separator,g.exterior_eq.symm ▸ g.right⟩
  rintro ⟨i,s,j⟩
  have g := exterior_gap i j
  refine ⟨_,g,s.1.1,?_⟩
  rw [← card_union_of_disjoint g.disjoint,exterior_pair,card_compl,← s.2,
    Nat.sub_add_cancel (card_le_univ _)]
  rfl

end DGraph

end
end Xu
