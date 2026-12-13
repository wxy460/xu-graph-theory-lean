import XuGraph.Chapter07.BoxSymmetric
import XuGraph.Chapter01.EulerComplements
import XuGraph.Chapter04.ConnectivityExamples
import XuGraph.Chapter07.AtomInduced

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

namespace Counter
open UGraph

abbrev C := cycleGraph 3
abbrev L := pathGraph 1
abbrev Q := C.symmetric.cartesian L.symmetric
abbrev Node := Fin 4 × Fin 2
def side : Finset Node := {(1,1),(2,0),(2,1),(3,1)}
def cut : Finset Node := {(1,0),(3,0),(0,1)}
def rest : Finset Node := {(0,0)}

theorem line : L.Complete := by
  unfold Complete Simple Loop Function.Injective Adj
  decide +kernel

theorem square : C.Connected := (C.euler_iff.mp (cycle_euler 3)).1

theorem link : L.Connected := by
  intro x y
  by_cases t : x = y
  · exact t ▸ Relation.ReflTransGen.refl
  exact .single (line.2 _ _ t)

theorem kappa : C.vertexConnectivity = 2 ∧ L.vertexConnectivity = 1 ∧
    Q.vertexConnectivity = 3 := by
  have a := (C.cycle_connectivity EulerExamples.square_simple square (cycle_regular 3)
    (by decide)).1
  have b : L.vertexConnectivity = 1 := (L.complete_connectivity line).1
  refine ⟨a,b,?_⟩
  rw [← same_vertex (bidirected C L),symmetric_vertex,vertex EulerExamples.square_simple
    line.1 square link,a,b]
  decide +kernel

theorem arcs (p q : Node) : Q.Arc p q ↔ (C.cartesian L).Adj p q :=
  ((bidirected C L p q).symm.trans (C.cartesian L).paired_arc)

theorem gap : Chain.Gap Q.step side rest := by
  refine ⟨⟨(2,1),by decide⟩,⟨(0,0),by decide⟩,by decide,?_⟩
  have h : ∀ x ∈ side, ∀ y ∈ rest, ¬(C.cartesian L).Adj x y := by
    unfold Adj
    decide +kernel
  exact fun x i y j e => h x i y j ((arcs _ _).mp e)

theorem sides : Q.KSides side rest := by
  refine ⟨gap,strong (C.symmetric_strong.mpr square) (L.symmetric_strong.mpr link),?_⟩
  rw [kappa.2.2]
  decide +kernel

theorem branch : Q.KSeparator cut ∧ Q.PositiveFragment side ∧ Q.fringe side = cut := by
  have a : Q.fringe side = cut := by
    have p : side ∪ rest = cutᶜ := by decide +kernel
    ext z
    have i := Finset.ext_iff.mp p z
    have j := Finset.ext_iff.mp sides.pair z
    simp only [mem_union,mem_compl] at i j
    tauto
  exact ⟨a ▸ sides.separator,⟨_,sides⟩,a⟩

private theorem keep {α : Type*} {x : α} {R S : Finset α} (i : x ∈ R) (j : x ∉ S) :
    x ∈ R \ S := mem_sdiff.mpr ⟨i,j⟩

theorem inside (h : (side : Set Node).Nonempty) : (Q.induce h).Strong := by
  let a : Node := (2,1)
  have z : a ∈ side := by decide
  have d : ∀ x ∈ side, x ≠ a → (C.cartesian L).Adj x a := by
    unfold Adj
    decide +kernel
  apply (DGraph.induce_strong_iff h).mpr
  intro T i j
  by_cases b : a ∈ T
  · obtain ⟨x,q,r⟩ := exists_of_ssubset j
    refine ⟨a,b,x,?_,(arcs _ _).mpr ((C.cartesian L).adj_symm
      (d x q (fun e => r (e.symm ▸ b))))⟩
    exact keep q r
  obtain ⟨x,p⟩ := i
  refine ⟨x,p,a,?_,(arcs _ _).mpr (d x (j.1 p) (fun e => b (e ▸ p)))⟩
  exact keep z b

theorem levels : atFirst side = {1,2,3} ∧ atFirst (flip side) = univ ∧
    row (flip cut) 0 = {1,3} ∧ row (flip cut) 1 = {0} := by
  refine ⟨?_,?_,?_,?_⟩
  · apply Finset.ext; simp only [mem_first]; decide +kernel
  · apply Finset.ext; simp only [mem_second]; decide +kernel
  · apply Finset.ext; simp only [mem_row,flip_at]; decide +kernel
  · apply Finset.ext; simp only [mem_row,flip_at]; decide +kernel

theorem fails : Q.KSeparator cut ∧ Q.PositiveFragment side ∧ atFirst side ≠ univ ∧
    atFirst (flip side) = univ ∧ (row (flip cut) 1).card < C.symmetric.vertexConnectivity ∧
    cut.card < L.order * C.symmetric.vertexConnectivity := by
  refine ⟨branch.1,branch.2.1,?_,levels.2.1,?_,?_⟩
  · rw [levels.1]; decide +kernel
  · rw [levels.2.2.2,symmetric_vertex,kappa.1]; decide
  rw [symmetric_vertex,kappa.1]; decide +kernel

end Counter

end Boxes

end
end Xu
