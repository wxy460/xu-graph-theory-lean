import XuGraph.Chapter04.SeparatedSides
import XuGraph.Chapter04.GlobalCuts
import XuGraph.Chapter02.RootedDistances
import XuGraph.Chapter07.EdgeOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

omit [Fintype V] in
theorem reverse_strong : D.reverse.Strong ↔ D.Strong :=
  ⟨fun h x y => (D.reverse_reaches y x).mp (h y x),
    fun h x y => (D.reverse_reaches x y).mpr (h y x)⟩

omit [Fintype V] in
theorem gap_reverse (g : Chain.Gap D.step A B) : Chain.Gap D.reverse.step B A :=
  ⟨g.right,g.left,g.disjoint.symm,fun y j x i t => g.missing x i y j (D.reverse_arc.mp t)⟩

theorem reverse_vertex_le (D : DGraph V E) : D.vertexConnectivity ≤ D.reverse.vertexConnectivity := by
  apply (Chain.gap_criterion (Chain.connectivity_bound D.step)).mpr
  intro A B g
  have l := gap_reverse (D := D.reverse) g
  rw [Nat.add_comm A.card]
  exact l.bound

theorem reverse_vertex (D : DGraph V E) : D.reverse.vertexConnectivity = D.vertexConnectivity :=
  le_antisymm (reverse_vertex_le D.reverse) (reverse_vertex_le D)

structure KSides (D : DGraph V E) [Fintype V] (A B : Finset V) : Prop extends Chain.Gap D.step A B where
  strong : D.Strong
  size : A.card + B.card + D.vertexConnectivity = D.order

def PositiveFragment (D : DGraph V E) [Fintype V] (A : Finset V) := ∃ B, D.KSides A B

def NegativeFragment (D : DGraph V E) [Fintype V] (A : Finset V) := ∃ B, D.KSides B A

def Fragment (D : DGraph V E) [Fintype V] (A : Finset V) :=
  D.PositiveFragment A ∨ D.NegativeFragment A

def atomicNumber (D : DGraph V E) [Fintype V] :=
  sInf {n | ∃ A, D.Fragment A ∧ A.card = n}

def KAtom (D : DGraph V E) [Fintype V] (A : Finset V) :=
  D.Fragment A ∧ A.card = D.atomicNumber

def PositiveAtom (D : DGraph V E) [Fintype V] (A : Finset V) :=
  D.PositiveFragment A ∧ A.card = D.atomicNumber

def NegativeAtom (D : DGraph V E) [Fintype V] (A : Finset V) :=
  D.NegativeFragment A ∧ A.card = D.atomicNumber

theorem KSides.rev (a : D.KSides A B) : D.reverse.KSides B A :=
  ⟨gap_reverse a.toGap,reverse_strong.mpr a.strong,by rw [reverse_vertex,add_comm B.card];exact a.size⟩

theorem reverse_positive : D.reverse.PositiveFragment A ↔ D.NegativeFragment A :=
  ⟨fun ⟨B,b⟩ => ⟨B,b.rev⟩,fun ⟨B,b⟩ => ⟨B,b.rev⟩⟩

theorem reverse_negative : D.reverse.NegativeFragment A ↔ D.PositiveFragment A :=
  ⟨fun ⟨B,b⟩ => ⟨B,b.rev⟩,fun ⟨B,b⟩ => ⟨B,b.rev⟩⟩

theorem reverse_fragment : D.reverse.Fragment A ↔ D.Fragment A := by
  rw [Fragment,reverse_positive,reverse_negative,or_comm,Fragment]

theorem reverse_atomic (D : DGraph V E) : D.reverse.atomicNumber = D.atomicNumber := by
  unfold atomicNumber
  simp_rw [reverse_fragment]

theorem reverse_atom : D.reverse.PositiveAtom A ↔ D.NegativeAtom A := by
  rw [PositiveAtom,reverse_positive,reverse_atomic,NegativeAtom]

theorem atom_sign : D.KAtom A ↔ D.PositiveAtom A ∨ D.NegativeAtom A :=
  or_and_right

theorem Fragment.nonempty (a : D.Fragment A) : A.Nonempty := by
  rcases a with ⟨_,t⟩|⟨_,t⟩
  · exact t.left
  exact t.right

theorem Fragment.bound (a : D.Fragment A) : D.atomicNumber ≤ A.card :=
  Nat.sInf_le (s := {n | ∃ A, D.Fragment A ∧ A.card = n}) ⟨A,a,rfl⟩

theorem KSides.left_bound (a : D.KSides A B) : D.atomicNumber ≤ A.card :=
  Fragment.bound (.inl ⟨_,a⟩)

theorem KSides.right_bound (a : D.KSides A B) : D.atomicNumber ≤ B.card :=
  Fragment.bound (.inr ⟨_,a⟩)

theorem Fragment.has_atom (a : D.Fragment A) : ∃ W, D.KAtom W :=
  Nat.sInf_mem (s := {n | ∃ A, D.Fragment A ∧ A.card = n}) ⟨_,A,a,rfl⟩

theorem has_atom (h : D.Strong) (p : ∃ x y, x ≠ y ∧ ¬D.Arc x y) : ∃ W, D.KAtom W := by
  obtain ⟨S,⟨_,t⟩,l⟩ := D.k_separator_exists h p
  obtain ⟨A,B,g,r⟩ := t.gap
  rw [l] at r
  exact Fragment.has_atom (D := D) (A := A) (.inl ⟨B,g,h,r⟩)

theorem atomic_bounds (a : D.KAtom A) :
    1 ≤ D.atomicNumber ∧ 2 * D.atomicNumber + D.vertexConnectivity ≤ D.order := by
  have i := card_pos.mpr a.1.nonempty
  have j := a.2
  refine ⟨by omega,?_⟩
  rcases a.1 with ⟨_,s⟩|⟨_,s⟩
  · have := s.right_bound
    have := s.size
    omega
  have := s.left_bound
  have := s.size
  omega

end DGraph

end
end Xu
