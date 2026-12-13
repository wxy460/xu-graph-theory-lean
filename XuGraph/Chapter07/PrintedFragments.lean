import XuGraph.Chapter07.FragmentSides

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

def PrintedPositive (D : DGraph V E) [Fintype V] (A : Finset V) :=
  A.Nonempty ∧ A ≠ univ ∧ D.KSeparator (D.fringe A)

def PrintedNegative (D : DGraph V E) [Fintype V] (A : Finset V) :=
  A.Nonempty ∧ A ≠ univ ∧ D.KSeparator (D.reverse.fringe A)

def PrintedFragment (D : DGraph V E) [Fintype V] (A : Finset V) :=
  D.PrintedPositive A ∨ D.PrintedNegative A

def PrintedAtom (D : DGraph V E) [Fintype V] (A : Finset V) :=
  D.PrintedFragment A ∧ ∀ B, D.PrintedFragment B → A.card ≤ B.card

theorem KSeparator.rev (s : D.KSeparator S) : D.reverse.KSeparator S := by
  obtain ⟨A,B,g,e⟩ := s.sides
  have i := g.rev.pair
  rw [union_comm,e] at i
  have v : S = D.reverse.fringe B := compl_injective i
  rw [v]
  exact g.rev.separator

theorem reverse_separator : D.reverse.KSeparator S ↔ D.KSeparator S :=
  ⟨fun s => s.rev,fun s => s.rev⟩

theorem reverse_printed : D.reverse.PrintedPositive A ↔ D.PrintedNegative A := by
  rw [PrintedPositive,PrintedNegative,reverse_separator]

theorem reverse_printed_fragment : D.reverse.PrintedFragment A ↔ D.PrintedFragment A := by
  rw [PrintedFragment,reverse_printed,show D.reverse.PrintedNegative A ↔
    D.PrintedPositive A from (reverse_printed (D := D.reverse)).symm]
  exact or_comm

theorem PositiveFragment.printed (a : D.PositiveFragment A) : D.PrintedPositive A := by
  obtain ⟨B,g⟩ := a
  obtain ⟨y,j⟩ := g.right
  exact ⟨g.left,fun e => disjoint_left.mp g.disjoint (e.symm ▸ mem_univ y) j,g.separator⟩

theorem Fragment.printed (a : D.Fragment A) : D.PrintedFragment A :=
  a.imp PositiveFragment.printed (fun b => reverse_printed.mp (reverse_positive.mpr b).printed)

theorem PrintedPositive.trim (a : D.PrintedPositive A) :
    D.PositiveFragment A ∨ ∃ C, C ⊂ A ∧ D.PositiveFragment C := by
  by_cases j : (D.exterior A).Nonempty
  · exact .inl (positive_iff.mpr ⟨a.1,a.2.2,j⟩)
  have e := D.exterior_pair A
  rw [not_nonempty_iff_eq_empty.mp j,union_empty] at e
  obtain ⟨C,T,g,b⟩ := a.2.2.sides
  have h : C ∪ T = A := b.trans e.symm
  obtain ⟨t,i⟩ := g.right
  have v : t ∈ A := h ▸ mem_union.mpr (Or.inr i)
  exact .inr ⟨C,⟨fun _ u => h ▸ mem_union.mpr (Or.inl u),
    fun m => disjoint_left.mp g.disjoint (m v) i⟩,T,g⟩

theorem PrintedPositive.lower (a : D.PrintedPositive A) :
    D.atomicNumber ≤ A.card ∧ (A.card = D.atomicNumber → D.PositiveAtom A) := by
  rcases a.trim with b|⟨C,h,B,g⟩
  · exact ⟨Fragment.bound (.inl b),fun i => ⟨b,i⟩⟩
  have p := g.left_bound.trans_lt (card_lt_card h)
  exact ⟨p.le,fun i => (p.ne i.symm).elim⟩

theorem PrintedNegative.lower (a : D.PrintedNegative A) :
    D.atomicNumber ≤ A.card ∧ (A.card = D.atomicNumber → D.NegativeAtom A) := by
  have l := (reverse_printed.mpr a).lower
  rwa [reverse_atomic,reverse_atom] at l

theorem printed_atom_iff : D.PrintedAtom A ↔ D.KAtom A := by
  constructor
  · rintro ⟨h,q⟩
    have e : ∃ C, D.KAtom C := by
      have i : ∃ S, D.KSeparator S := h.elim (fun t => ⟨_,t.2.2⟩) (fun t => ⟨_,t.2.2⟩)
      obtain ⟨_,s⟩ := i
      obtain ⟨B,T,g,_⟩ := s.sides
      exact Fragment.has_atom (D := D) (A := B) (.inl ⟨T,g⟩)
    obtain ⟨C,c⟩ := e
    have p := (q C c.1.printed).trans c.2.le
    exact atom_sign.mpr (h.imp (fun t => t.lower.2 (le_antisymm p t.lower.1))
      (fun t => t.lower.2 (le_antisymm p t.lower.1)))
  rintro ⟨h,l⟩
  exact ⟨h.printed,fun B t => l.le.trans (t.elim (fun u => u.lower.1) (fun u => u.lower.1))⟩

theorem printed_positive_atom : D.PrintedAtom A ∧ D.PrintedPositive A ↔ D.PositiveAtom A :=
  ⟨fun ⟨h,p⟩ => p.lower.2 (printed_atom_iff.mp h).2,
   fun a => ⟨printed_atom_iff.mpr (atom_sign.mpr (.inl a)),a.1.printed⟩⟩

theorem printed_negative_atom : D.PrintedAtom A ∧ D.PrintedNegative A ↔ D.NegativeAtom A :=
  ⟨fun ⟨h,p⟩ => p.lower.2 (printed_atom_iff.mp h).2,
   fun a => ⟨printed_atom_iff.mpr (atom_sign.mpr (.inr a)),reverse_printed.mp (reverse_positive.mpr a.1).printed⟩⟩

end DGraph

end
end Xu
