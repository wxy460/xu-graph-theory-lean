import XuGraph.Chapter07.AtomDegree
import XuGraph.Chapter07.PrintedFragments

namespace Xu
open Finset
open scoped Classical
noncomputable section


namespace AtomExample

set_option maxHeartbeats 900000
set_option maxRecDepth 2000

def D : DGraph (Fin 5) (Fin 11) :=
  ⟨inferInstance,![(0,1),(1,0),(0,2),(1,2),(2,0),(2,3),(2,4),(3,4),(4,3),(3,1),(4,1)]⟩

def A : Finset (Fin 5) := {0,1}
def B : Finset (Fin 5) := {3,4}
def S : Finset (Fin 5) := {1}
def R : Finset (Fin 5) := {0,2}
def F : Finset (Fin 5) := {0,2,3,4}

theorem simple : D.Simple := by
  constructor
  · unfold DGraph.Loop
    decide +kernel
  intro a b
  exact (show ∀ a b, D.ends a = D.ends b → a = b by decide +kernel) a b

theorem strong : D.Strong := by
  have l : ∀ x y, x = y ∨ D.Arc x y ∨ (∃ z, D.Arc x z ∧ D.Arc z y) ∨
      (∃ z w, D.Arc x z ∧ D.Arc z w ∧ D.Arc w y) := by
    unfold DGraph.Arc
    decide +kernel
  intro x y
  rcases l x y with rfl|h|⟨z,i,j⟩|⟨z,w,i,j,k⟩
  · exact .refl
  · exact .single h
  · exact .tail (.single i) j
  exact .tail (.tail (.single i) j) k

theorem degree : 2 ≤ D.minDegree := by
  apply le_min
  · exact le_inf' univ_nonempty D.outDegree (fun x _ => (show ∀ x, 2 ≤ D.outDegree x by decide +kernel) x)
  exact le_inf' univ_nonempty D.inDegree (fun x _ => (show ∀ x, 2 ≤ D.inDegree x by decide +kernel) x)

theorem gap : Chain.Gap D.step A B :=
  ⟨⟨0,by decide⟩,⟨3,by decide⟩,by decide,by decide +kernel⟩

theorem kappa : D.vertexConnectivity = 1 := by
  have b : A.card + B.card + D.vertexConnectivity ≤ D.order := gap.bound
  rw [show A.card = 2 by decide,show B.card = 2 by decide,show D.order = 5 by decide] at b
  exact le_antisymm (by omega) (D.one_connected.mpr strong)

theorem sides : D.KSides A B ∧ D.KSides B R :=
  ⟨⟨gap,strong,by rw [kappa];decide⟩,
   ⟨⟨⟨3,by decide⟩,⟨2,by decide⟩,by decide,by decide +kernel⟩,strong,by rw [kappa];decide⟩⟩

theorem atomic : D.atomicNumber = 2 := by
  obtain ⟨C,c⟩ := DGraph.Fragment.has_atom (D := D) (A := A) (.inl ⟨_,sides.1⟩)
  have l := c.1.degree_bound simple
  have t := degree
  have u := c.2
  have b := sides.1.left_bound
  rw [kappa] at l
  rw [show A.card = 2 by decide] at b
  omega

theorem atoms : D.PositiveAtom A ∧ D.PositiveAtom B :=
  ⟨⟨⟨_,sides.1⟩,by rw [atomic];decide⟩,⟨⟨_,sides.2⟩,by rw [atomic];decide⟩⟩

theorem fringes : D.fringe A = {2} ∧ D.fringe B = S ∧ D.fringe F = S := by
  refine ⟨?_,?_,?_⟩ <;> apply Finset.ext <;> simp only [DGraph.mem_fringe,DGraph.Arc] <;> decide +kernel

theorem cut : D.KSeparator S := fringes.2.1 ▸ sides.2.separator

theorem directed_exception : D.PositiveAtom A ∧ D.KSeparator S ∧
    (A ∩ S).Nonempty ∧ ¬ A ⊆ S :=
  ⟨atoms.1,cut,⟨1,by decide⟩,fun h => (show (0 : Fin 5) ∉ S by decide) (h (by decide))⟩

theorem empty_exterior : D.exterior F = ∅ := by
  rw [DGraph.exterior,fringes.2.2]
  apply Finset.ext
  simp only [mem_compl,mem_union,notMem_empty,iff_false,not_not]
  decide

theorem printed_exception : (D.PrintedAtom A ∧ D.PrintedPositive A) ∧
    D.PrintedPositive F ∧ (A ∩ F).Nonempty ∧ ¬ A ⊆ F ∧ ¬ D.PositiveFragment F := by
  refine ⟨DGraph.printed_positive_atom.mpr atoms.1,⟨⟨0,by decide⟩,by decide,?_⟩,
    ⟨0,by decide⟩,fun h => (show (1 : Fin 5) ∉ F by decide) (h (by decide)),?_⟩
  · rw [fringes.2.2]
    exact cut
  intro f
  exact (DGraph.positive_iff.mp f).2.2.ne_empty empty_exterior

end AtomExample

end
end Xu
