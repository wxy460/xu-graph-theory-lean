import XuGraph.Chapter06.KYPotential

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

variable {X W : Finset V} {f : V → V}

def compressed (G : SimpleGraph V) (S X : Finset V) (f : V → V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (a ∈ X ∧ b ∈ X ∨
    ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ f u = a ∧ f v = b)
  symm := by
    rintro a b ⟨d,h⟩
    refine ⟨d.symm,?_⟩
    rcases h with t|⟨u,i,v,j,e,p,q⟩
    · exact .inl t.symm
    exact .inr ⟨v,j,u,i,e.symm,q,p⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def reduced (S R X : Finset V) := (S \ R) ∪ X

structure Collapse (S R X : Finset V) (f : V → V) : Prop where
  within : R ⊆ S
  marked : X ⊆ R
  move : ∀ u ∈ R, f u ∈ X
  fixed : ∀ u ∉ R, f u = u

namespace Collapse

theorem inside (a : Collapse S R X f) : reduced S R X ⊆ S :=
  union_subset sdiff_subset (a.marked.trans a.within)

theorem smaller (a : Collapse S R X f) (m : #X < #R) :
    #(reduced S R X) < #S := by
  have d := card_union_le (S \ R) X
  have := card_sdiff_add_card_eq_card a.within
  unfold reduced
  omega

theorem image (a : Collapse S R X f) (i : x ∈ S) : f x ∈ reduced S R X := by
  by_cases h : x ∈ R
  · exact mem_union_right _ (a.move x h)
  rw [a.fixed x h]
  exact mem_union_left _ (mem_sdiff.mpr ⟨i,h⟩)

theorem color (a : Collapse S R X f) (d : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → f u ≠ f v)
    {c : V → Fin 3} (p : Proper (compressed G S X f) (reduced S R X) c) :
    Proper G S (c ∘ f) := by
  intro u i v j e
  refine p (a.image i) (a.image j) ⟨?_,.inr ⟨u,i,v,j,e,rfl,rfl⟩⟩
  intro t
  by_cases h : u ∈ R <;> by_cases k : v ∈ R
  · exact d _ h _ k e t
  · have m := a.marked (a.move u h)
    rw [t,a.fixed v k] at m
    exact k m
  · have m := a.marked (a.move v k)
    rw [← t,a.fixed u h] at m
    exact h m
  rw [a.fixed u h,a.fixed v k] at t
  exact e.ne t

theorem outside (w : W ⊆ reduced S R X) :
    W \ X ⊆ S \ R := by
  intro u i
  obtain ⟨h,d⟩ := mem_sdiff.mp i
  exact (mem_union.mp (w h)).resolve_right d

theorem lift_subset (a : Collapse S R X f) (w : W ⊆ reduced S R X) :
    R ∪ (W \ X) ⊆ S :=
  union_subset a.within ((outside w).trans sdiff_subset)

theorem preimage (a : Collapse S R X f) (i : f x ∈ W) :
    x ∈ R ∪ (W \ X) := by
  by_cases h : x ∈ R
  · exact mem_union_left _ h
  rw [a.fixed x h] at i
  exact mem_union_right _ (mem_sdiff.mpr ⟨i,fun j => h (a.marked j)⟩)

theorem unmarked (a : Collapse S R X f) (n : Disjoint W X) :
    pairs (compressed G S X f) W ⊆ pairs G W := by
  rintro ⟨u,v⟩ h
  obtain ⟨i,j,_,e⟩ := mem_pairs.mp h
  rcases e with z|⟨p,_,q,_,l,rfl,rfl⟩
  · exact (disjoint_left.mp n i z.1).elim
  have d : p ∉ R := fun r => disjoint_left.mp n i (a.move p r)
  have b : q ∉ R := fun r => disjoint_left.mp n j (a.move q r)
  refine mem_pairs.mpr ⟨i,j,?_⟩
  rwa [a.fixed p d,a.fixed q b]

def kept (G : SimpleGraph V) (R X W : Finset V) (f : V → V) :=
  (pairs G (R ∪ (W \ X)) \ pairs G R).filter fun p => f p.1 ∈ W ∧ f p.2 ∈ W

theorem cover (a : Collapse S R X f) :
    pairs (compressed G S X f) W ⊆
      (W ∩ X).offDiag ∪ (kept G R X W f).image (Prod.map f f) := by
  rintro ⟨u,v⟩ h
  obtain ⟨i,j,d,e⟩ := mem_pairs.mp h
  by_cases m : u ∈ X ∧ v ∈ X
  · exact mem_union_left _ (mem_offDiag.mpr ⟨mem_inter.mpr ⟨i,m.1⟩,mem_inter.mpr ⟨j,m.2⟩,d⟩)
  obtain ⟨p,_,q,_,l,rfl,rfl⟩ := e.resolve_left m
  refine mem_union_right _ (mem_image.mpr ⟨(p,q),?_,rfl⟩)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_pairs.mpr
    ⟨a.preimage i,a.preimage j,l⟩,?_⟩,i,j⟩
  intro n
  obtain ⟨r,t,_⟩ := mem_pairs.mp n
  exact m ⟨a.move _ r,a.move _ t⟩

theorem count (a : Collapse S R X f) (G : SimpleGraph V) :
    #(pairs (compressed G S X f) W) ≤ #((W ∩ X).offDiag) + #(kept G R X W f) :=
  (card_le_card a.cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem loss (G : SimpleGraph V) :
    #(kept G R X W f) + #(pairs G R) ≤ #(pairs G (R ∪ (W \ X))) := by
  have h : pairs G R ⊆ pairs G (R ∪ (W \ X)) := pairs_mono subset_union_left
  exact (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _).trans
    (card_sdiff_add_card_eq_card h).le

theorem lost_pair (i : x ∈ R) (j : y ∈ W \ X) (e : G.Adj x y) (v : y ∉ R) (d : f x ∉ W) :
    #(kept G R X W f) + #(pairs G R) < #(pairs G (R ∪ (W \ X))) := by
  have s : kept G R X W f ⊂ pairs G (R ∪ (W \ X)) \ pairs G R := by
    refine ⟨filter_subset _ _,fun h => d (mem_filter.mp (h (show (x,y) ∈ _ from ?_))).2.1⟩
    exact mem_sdiff.mpr ⟨mem_pairs.mpr ⟨mem_union_left _ i,mem_union_right _ j,e⟩,
      fun m => v (mem_pairs.mp m).2.1⟩
  exact (Nat.add_lt_add_right (card_lt_card s) _).trans_eq
    (card_sdiff_add_card_eq_card (pairs_mono subset_union_left))

theorem sizes (w : W ⊆ reduced S R X) :
    #(R ∪ (W \ X)) + #(W ∩ X) = #R + #W := by
  have u : Disjoint R (W \ X) := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (outside w j)).2 i
  rw [card_union_of_disjoint u,add_assoc,card_sdiff_add_card_inter]

end Collapse

end
end Xu.KY
