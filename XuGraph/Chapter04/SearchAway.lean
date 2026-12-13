import XuGraph.Chapter04.VertexMenger

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) [DecidableEq V] [Fintype E] {x y : V}

def expandAway (S A : Finset V) : Finset V :=
  A ∪ (univ.filter (fun i => D.tail i ∈ A ∧ D.tail i ∉ S ∧ D.head i ∉ S)).image D.head

def searchAway (S : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => D.expandAway S (searchAway S x n)

theorem expand_mem (S A : Finset V) : y ∈ D.expandAway S A ↔
    y ∈ A ∨ ∃ v ∈ A, v ∉ S ∧ y ∉ S ∧ D.Arc v y := by
  rw [expandAway,mem_union]
  apply or_congr_right
  constructor
  · intro m
    obtain ⟨e,t,rfl⟩ := mem_image.mp m
    obtain ⟨i,j,k⟩ := (mem_filter.mp t).2
    exact ⟨_,i,j,k,e,rfl⟩
  rintro ⟨v,i,j,k,e,w⟩
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simp [tail,head,w,i,j,k]⟩,
    by rw [head,w]⟩

theorem search_sound (S : Finset V) (n : ℕ) (h : y ∈ D.searchAway S x n) :
    Chain.Avoiding D.step S x y := by
  induction n generalizing y with
  | zero =>
    have t : y = x := mem_singleton.mp h
    subst y;exact .refl
  | succ n ih =>
    rcases (D.expand_mem S _).mp h with m|⟨v,i,j,k,t⟩
    · exact ih m
    exact Relation.ReflTransGen.tail (ih i) ⟨j,k,t⟩

theorem search_fix (S : Finset V) (x : V) (n : ℕ) :
    D.expandAway S (D.searchAway S x n) = D.searchAway S x n ∨
      n < (D.searchAway S x n).card := by
  induction n with
  | zero => exact .inr (by simp [searchAway])
  | succ n ih =>
    rw [searchAway]
    rcases ih with h|h
    · exact .inl (by rw [h];exact h)
    by_cases u : D.expandAway S (D.searchAway S x n) = D.searchAway S x n
    · exact .inl (by rw [u];exact u)
    exact .inr (lt_of_le_of_lt h (card_lt_card
      ⟨subset_union_left,fun t => u (Subset.antisymm t subset_union_left)⟩))

variable [Fintype V]

theorem search_iff (S : Finset V) :
    y ∈ D.searchAway S x (Fintype.card V) ↔ Chain.Avoiding D.step S x y := by
  refine ⟨D.search_sound _ _,fun h => ?_⟩
  have r := (D.search_fix S x (Fintype.card V)).resolve_right
    (not_lt_of_ge (card_le_univ _))
  induction h with
  | refl =>
    have t (n : ℕ) : x ∈ D.searchAway S x n := by
      induction n with
      | zero => exact mem_singleton_self _
      | succ n ih => exact mem_union_left _ ih
    exact t _
  | tail _ e ih =>
    rw [← r,D.expand_mem]
    exact .inr ⟨_,ih,e⟩

def blockingSets (x y : V) : Finset (Finset V) :=
  ((univ.erase x).erase y).powerset.filter
    (fun S => y ∉ D.searchAway S x (Fintype.card V))

theorem blocking_iff {S : Finset V} :
    S ∈ D.blockingSets x y ↔ Chain.Separator D.step x y S := by
  rw [blockingSets,mem_filter,mem_powerset,D.search_iff]
  constructor
  · rintro ⟨h,t⟩
    exact (Chain.separator_iff (fun i => (mem_erase.mp (mem_erase.mp (h i)).2).1 rfl)
      (fun i => (mem_erase.mp (h i)).1 rfl)).mpr t
  intro m
  exact ⟨fun v i => mem_erase.mpr ⟨fun a => m.2.1 (a ▸ i),mem_erase.mpr
    ⟨fun a => m.1 (a ▸ i),mem_univ _⟩⟩,(Chain.separator_iff m.1 m.2.1).mp m⟩

end Xu.DGraph
