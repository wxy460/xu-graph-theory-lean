import XuGraph.Chapter07.BoxLines

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

open DGraph

def Blocked (D : DGraph V E) (J : DGraph W F) (A S : Finset (V × W)) :=
  ∀ a ∈ A, ∀ b ∉ A, (D.cartesian J).Arc a b → b ∈ S

theorem blocked [Fintype V] [Fintype W] :
    Blocked D J A S ↔ (D.cartesian J).fringe A ⊆ S := by
  constructor
  · intro h b i
    obtain ⟨j,a,k,e⟩ := mem_fringe.mp i
    exact h a k b j e
  exact fun t a i b j e => t (mem_fringe.mpr ⟨j,a,i,e⟩)

theorem gap_blocked [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (g : Chain.Gap (D.cartesian J).step A B) :
    Blocked D J A (A ∪ B)ᶜ := by
  intro a i b j e
  exact mem_compl.mpr fun m => (mem_union.mp m).elim j (fun k => g.missing _ i _ k e)

variable [Fintype W]

theorem Blocked.within (b : Blocked D J A S) (x : V) :
    J.fringe (row A x) ⊆ row S x := by
  intro u i
  obtain ⟨j,v,k,r⟩ := mem_fringe.mp i
  exact mem_row.mpr (b _ (mem_row.mp k) _ (mt mem_row.mpr j)
    ((D.cartesian_arc J _ _).mpr (.inr ⟨rfl,r⟩)))

theorem Blocked.across (b : Blocked D J A S) (j : y ∉ atFirst A) (h : D.Arc x y) :
    row A x ⊆ row S y := by
  intro u i
  exact mem_row.mpr (b _ (mem_row.mp i) _ (fun m => j (first_mem m))
    ((D.cartesian_arc J _ _).mpr (.inl ⟨h,rfl⟩)))

theorem two_rows (b : Blocked D J A S) (j : y ∉ atFirst A) (h : D.Arc x y) :
    (J.fringe (row A x)).card + (row A x).card ≤ (row S x).card + (row S y).card :=
  Nat.add_le_add (card_le_card (b.within _)) (card_le_card (b.across j h))

theorem row_union [DecidableEq W] (b : Blocked D J A S) (j : y ∉ atFirst A) (h : D.Arc x y) :
    (row A x ∪ J.fringe (row A x)).card ≤ (row S x).card + (row S y).card := by
  rw [card_union_of_disjoint (J.fringe_disjoint _),Nat.add_comm]
  exact two_rows b j h

theorem fringe_positive (c : J.Strong) (i : U.Nonempty) (j : ∃ u, u ∉ U) :
    1 ≤ (J.fringe U).card := by
  obtain ⟨x,h,y,k,e⟩ := leaves c i j
  exact card_pos.mpr ⟨_,mem_fringe.mpr ⟨k,_,h,e⟩⟩

theorem support_rows [Fintype V] [DecidableEq V] (b : Blocked D J A S) (c : J.Strong)
    (p : ∃ u, u ∉ atFirst (flip A)) (i : x ∈ atFirst A ∪ D.fringe (atFirst A)) :
    1 ≤ (row S x).card := by
  rcases mem_union.mp i with j|j
  · obtain ⟨u,m⟩ := p
    exact (fringe_positive c (first_iff.mp j) ⟨u,fun k => m (row_subset A x k)⟩).trans
      (card_le_card (b.within _))
  obtain ⟨j,y,l,h⟩ := mem_fringe.mp j
  exact (card_pos.mpr (first_iff.mp l)).trans_le (card_le_card (b.across j h))

variable [Fintype F] [DecidableEq W]

theorem fringe_bound (s : J.Simple) (i : U.Nonempty) :
    J.minOut + 1 ≤ (U ∪ J.fringe U).card := by
  obtain ⟨u,i⟩ := i
  have b : J.minOut ≤ J.outDegree u := inf'_le _ (mem_univ u)
  have h : insert u (univ.filter (J.Arc u)) ⊆ U ∪ J.fringe U := by
    intro v j
    by_cases r : v ∈ U
    · exact mem_union_left _ r
    have k := (mem_insert.mp j).resolve_left (fun e => r (e.symm ▸ i))
    exact mem_union_right _ (mem_fringe.mpr ⟨r,u,i,(mem_filter.mp k).2⟩)
  have e := card_le_card h
  rw [card_insert_of_notMem (fun j => J.arc_distinct s (mem_filter.mp j).2 rfl)] at e
  rw [J.out_card s] at b
  exact (Nat.add_le_add_right b 1).trans e

theorem separate_pair (c : D.Strong) (s : J.Simple) (b : Blocked D J A S)
    (a : A.Nonempty) (p : ∃ x, x ∉ atFirst A) :
    ∃ x ∈ atFirst A, ∃ y ∉ atFirst A, D.Arc x y ∧
      J.minOut + 1 ≤ (row S x).card + (row S y).card := by
  obtain ⟨x,i,y,j,e⟩ := leaves c (first_nonempty a) p
  exact ⟨x,i,y,j,e,(fringe_bound s (first_iff.mp i)).trans (row_union b j e)⟩

theorem separate_pair_in (c : D.Strong) (s : J.Simple) (b : Blocked D.reverse J.reverse A S)
    (a : A.Nonempty) (p : ∃ x, x ∉ atFirst A) :
    ∃ x ∈ atFirst A, ∃ y ∉ atFirst A, D.Arc y x ∧
      J.minIn + 1 ≤ (row S x).card + (row S y).card := by
  obtain ⟨x,i,y,j,e,r⟩ := separate_pair (reverse_strong.mpr c) (J.reverse_simple s) b a p
  rw [minOut,show J.reverse.outDegree = J.inDegree from funext fun t =>
    (J.reverse_degrees t).1] at r
  exact ⟨x,i,y,j,D.reverse_arc.mp e,r⟩

end Boxes

end
end Xu
