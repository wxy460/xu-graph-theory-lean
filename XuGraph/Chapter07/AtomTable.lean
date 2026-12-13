import XuGraph.Chapter07.AtomExample
import XuGraph.Chapter07.AtomIntersection

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace AtomExample

variable {U T : Finset (Fin 5)}

theorem table (g : D.KSides U T) : (U = A ∧ T = B) ∨ (U = B ∧ T = R) := by
  have p := g.size
  have l := g.left_bound
  have r := g.right_bound
  rw [atomic] at l r
  rw [kappa,show D.order = 5 by decide] at p
  have m : D.PositiveAtom U := ⟨⟨_,g⟩,by rw [atomic];omega⟩
  by_cases h : U = A
  · left
    subst U
    exact ⟨rfl,g.exterior_eq.symm.trans sides.1.exterior_eq⟩
  by_cases j : U = B
  · right
    subst U
    exact ⟨rfl,g.exterior_eq.symm.trans sides.2.exterior_eq⟩
  have z : U ⊆ {2} := by
    have w : ∀ x : Fin 5, x ∉ A → x ∉ B → x ∈ ({2} : Finset (Fin 5)) := by decide
    intro x i
    exact w x (disjoint_left.mp (m.disjoint atoms.1 h) i) (disjoint_left.mp (m.disjoint atoms.2 j) i)
  have f := card_le_card z
  rw [card_singleton] at f
  omega

theorem cuts : D.KSeparator T ↔ T = S ∨ T = {2} := by
  constructor
  · intro h
    obtain ⟨U,V,g,l⟩ := h.sides
    have t : T = D.fringe U := by
      ext x
      have e := Finset.ext_iff.mp (l.symm.trans g.pair) x
      simpa only [mem_compl,not_iff_not] using e
    rcases table g with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inr (t.trans fringes.1)
    exact .inl (t.trans fringes.2.1)
  rintro (rfl|rfl)
  · exact cut
  exact fringes.1 ▸ sides.1.separator

theorem positive : D.PositiveFragment U ↔ U = A ∨ U = B := by
  constructor
  · rintro ⟨T,g⟩
    exact (table g).imp And.left And.left
  rintro (rfl|rfl)
  · exact atoms.1.1
  exact atoms.2.1

theorem negative : D.NegativeFragment U ↔ U = B ∨ U = R := by
  constructor
  · rintro ⟨T,g⟩
    exact (table g).imp And.right And.right
  rintro (rfl|rfl)
  · exact ⟨_,sides.1⟩
  exact ⟨_,sides.2⟩

theorem all_atoms : D.Fragment U ↔ D.KAtom U := by
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  rw [atomic]
  rcases h with p|p
  · rcases positive.mp p with rfl|rfl <;> decide
  rcases negative.mp p with rfl|rfl <;> decide

def allArcs := (List.finRange 11).map D.ends

def vertices := (List.finRange 5).sublists.filter (fun l => l.length != 0 && l.length != 5)

def adjacent (rev : Bool) (l : List (Fin 5)) (y : Fin 5) : Bool :=
  !(l.contains y) && allArcs.any fun p =>
    if rev then p.1 == y && l.contains p.2 else p.2 == y && l.contains p.1

def border (rev : Bool) (l : List (Fin 5)) := (List.finRange 5).filter (adjacent rev l)

theorem border_iff {y : Fin 5} {rev : Bool} {l : List (Fin 5)} :
    y ∈ border rev l ↔ y ∈ (if rev then D.reverse else D).fringe l.toFinset := by
  have h (i j : Fin 5) : (i,j) ∈ allArcs ↔ D.Arc i j := by simp [allArcs,DGraph.Arc]
  rw [DGraph.mem_fringe]
  simp only [border,adjacent,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,List.any_eq_true,List.mem_toFinset]
  cases rev <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.and_eq_true,beq_iff_eq,
    DGraph.reverse_arc,List.contains_iff_mem] <;> constructor
  · rintro ⟨i,⟨a,b⟩,j,rfl,k⟩
    exact ⟨i,a,k,(h a b).mp j⟩
  · rintro ⟨i,a,k,m⟩
    exact ⟨i,(a,y),(h a y).mpr m,rfl,k⟩
  · rintro ⟨i,⟨a,b⟩,j,rfl,k⟩
    exact ⟨i,b,k,(h a b).mp j⟩
  rintro ⟨i,b,k,m⟩
  exact ⟨i,(y,b),(h y b).mpr m,rfl,k⟩

theorem listing : vertices.length = 30 ∧ vertices.Nodup := by decide +kernel

end AtomExample

end
end Xu
