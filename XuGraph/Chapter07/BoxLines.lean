import XuGraph.Chapter07.BoxProperties
import XuGraph.Chapter07.FragmentSides

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

def row [Fintype W] (A : Finset (V × W)) (x : V) : Finset W :=
  univ.filter fun u => (x,u) ∈ A

def atFirst (A : Finset (V × W)) : Finset V := A.image Prod.fst

def flip (A : Finset (V × W)) : Finset (W × V) := A.map (Equiv.prodComm V W).toEmbedding

@[simp] theorem mem_flip {p : V × W} : p.swap ∈ flip A ↔ p ∈ A :=
  mem_map' (Equiv.prodComm V W).toEmbedding

@[simp] theorem flip_at : (u,x) ∈ flip A ↔ (x,u) ∈ A := mem_flip (p := (x,u))

@[simp] theorem flip_flip (A : Finset (V × W)) : flip (flip A) = A := by
  ext ⟨a,b⟩
  simp

@[simp] theorem card_flip (A : Finset (V × W)) : (flip A).card = A.card := card_map _

theorem mem_first : x ∈ atFirst A ↔ ∃ u, (x,u) ∈ A := by
  simp [atFirst]

theorem mem_second : u ∈ atFirst (flip A) ↔ ∃ x, (x,u) ∈ A := by
  simp [mem_first]

theorem first_mem (i : (x,u) ∈ A) : x ∈ atFirst A := mem_first.mpr ⟨u,i⟩

theorem second_mem (i : (x,u) ∈ A) : u ∈ atFirst (flip A) := mem_second.mpr ⟨x,i⟩

theorem reverse_box (D : DGraph V E) (J : DGraph W F) :
    (D.cartesian J).reverse = D.reverse.cartesian J.reverse := by
  apply DGraph.ext
  funext a
  cases a <;> rfl

theorem flip_gap (g : Chain.Gap (D.cartesian J).step A B) :
    Chain.Gap (J.cartesian D).step (flip A) (flip B) := by
  obtain ⟨a,i⟩ := g.left
  obtain ⟨b,j⟩ := g.right
  refine ⟨⟨_,mem_flip.mpr i⟩,⟨_,mem_flip.mpr j⟩,?_,?_⟩
  · apply disjoint_left.mpr
    rintro ⟨u,x⟩ h k
    exact disjoint_left.mp g.disjoint (flip_at.mp h) (flip_at.mp k)
  rintro ⟨u,x⟩ h ⟨v,y⟩ k r
  apply g.missing _ (flip_at.mp h) _ (flip_at.mp k)
  rw [show (∃ e, (D.cartesian J).step e (x,u) (y,v)) ↔ _ from D.cartesian_arc J _ _]
  exact ((J.cartesian_arc D _ _).mp r).elim (fun a => .inr a.symm) fun a => .inl a.symm

theorem reverse_gap (g : Chain.Gap (D.cartesian J).step A B) :
    Chain.Gap (D.reverse.cartesian J.reverse).step B A :=
  reverse_box D J ▸ DGraph.gap_reverse g

theorem first_nonempty (h : A.Nonempty) : (atFirst A).Nonempty := h.image _

theorem leaves (c : D.Strong) (i : T.Nonempty) (j : ∃ x, x ∉ T) :
    ∃ x ∈ T, ∃ y ∉ T, D.Arc x y := by
  obtain ⟨y,m⟩ := j
  obtain ⟨e,p,q⟩ := D.strong_iff_cut.mp c T (coe_nonempty.mpr i) ⟨y,m⟩
  exact ⟨D.tail e,p,D.head e,q,e,rfl⟩

variable [Fintype W]

@[simp] theorem mem_row : u ∈ row A x ↔ (x,u) ∈ A := by simp [row]

theorem first_iff : x ∈ atFirst A ↔ (row A x).Nonempty := by
  simp [mem_first,Finset.Nonempty]

theorem row_subset (A : Finset (V × W)) (x : V) : row A x ⊆ atFirst (flip A) :=
  fun _ i => second_mem (mem_row.mp i)

theorem row_card (A : Finset (V × W)) (x : V) :
    (row A x).card = (A.filter (·.1 = x)).card := by
  apply card_bij' (fun u _ => (x,u)) (fun p _ => p.2)
  · exact fun _ h => mem_filter.mpr ⟨mem_row.mp h,rfl⟩
  · rintro ⟨y,u⟩ h
    obtain ⟨j,rfl⟩ := mem_filter.mp h
    exact mem_row.mpr j
  · exact fun _ _ => rfl
  · exact fun a i => Prod.ext (mem_filter.mp i).2.symm rfl

theorem sum_rows [Fintype V] (A : Finset (V × W)) :
    ∑ x, (row A x).card = A.card := by
  simp only [row_card]
  exact (card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)).symm

theorem full_line (n : x ∈ atFirst A) (p : x ∈ atFirst B)
    (g : Chain.Gap (D.cartesian J).step A B) :
    Chain.Gap J.step (row A x) (row B x) := by
  refine ⟨first_iff.mp n,first_iff.mp p,disjoint_left.mpr fun u i j =>
    disjoint_left.mp g.disjoint (mem_row.mp i) (mem_row.mp j),?_⟩
  intro u i v j a
  exact g.missing _ (mem_row.mp i) _ (mem_row.mp j) ((D.cartesian_arc J _ _).mpr (.inr ⟨rfl,a⟩))

end Boxes

end
end Xu
