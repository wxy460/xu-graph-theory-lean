import XuGraph.Chapter07.CirculantExamples
import XuGraph.Chapter07.DeletionOrbits
import XuGraph.Chapter01.LineDistance

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {u v : V}

theorem EdgeTransitive.map_arc (t : D.EdgeTransitive) (a : D.Arc x y) (b : D.Arc u v) :
    ∃ p : D.pointGroup, p.val x = u ∧ p.val y = v := by
  obtain ⟨e,h⟩ := a
  obtain ⟨f,k⟩ := b
  have eq := t e f
  simpa [EdgeSimilar,tail,head,h,k] using eq

theorem EdgeTransitive.opposite (t : D.EdgeTransitive) (a : D.Arc x y) (b : D.Arc y x) :
    ∀ u v, D.Arc u v → D.Arc v u := by
  intro i j h
  obtain ⟨p,rfl,rfl⟩ := t.map_arc a h
  exact (p.property y x).mp b

def figure79D := Circulant.directed ({1,2} : Finset (Fin 4))

theorem figure79_left :
    figure79D.Simple ∧ figure79D.VertexTransitive ∧ ¬figure79D.EdgeTransitive := by
  refine ⟨Circulant.simple (by decide),Circulant.transitive _,fun h => ?_⟩
  have c := h.opposite (x := 0) (y := 2) ((Circulant.arc _ _ _).mpr (by decide))
    ((Circulant.arc _ _ _).mpr (by decide)) 0 1 ((Circulant.arc _ _ _).mpr (by decide))
  exact (by decide : (0 : Fin 4) - 1 ∉ ({1,2} : Finset _)) ((Circulant.arc _ _ _).mp c)

def fork79 : LooplessRel (Fin 3) :=
  ⟨fun i j => i = 0 ∧ j ≠ 0,fun _ h => h.2 h.1⟩

def figure79H := fork79.digraph

theorem figure79_right :
    figure79H.Simple ∧ figure79H.EdgeTransitive ∧ ¬figure79H.VertexTransitive := by
  have a (i j) : figure79H.Arc i j ↔ i = 0 ∧ j ≠ 0 := fork79.digraph_arc _ _
  refine ⟨fork79.digraph_simple,fun e f => ?_,fun h => ?_⟩
  · have u := (a _ _).mp (show figure79H.Arc (figure79H.tail e) (figure79H.head e) from ⟨e,rfl⟩)
    have v := (a _ _).mp (show figure79H.Arc (figure79H.tail f) (figure79H.head f) from ⟨f,rfl⟩)
    let p := Equiv.swap (figure79H.head e) (figure79H.head f)
    have fixed : p 0 = 0 := Equiv.swap_apply_of_ne_of_ne u.2.symm v.2.symm
    have ii (w) : p w = 0 ↔ w = 0 := by simpa only [fixed] using
      (p.injective.eq_iff (a := w) (b := 0))
    refine ⟨⟨p,fun i j => ?_⟩,?_,Equiv.swap_apply_left _ _⟩
    · simp only [a,ii,ne_eq]
    change p _ = _
    rw [u.1,v.1,fixed]
  obtain ⟨p,hp⟩ := h 0 1
  have g := ((a _ _).mp ((p.property 0 1).mp ((a 0 1).mpr ⟨rfl,by decide⟩))).1
  exact (by decide : (1 : Fin 3) ≠ 0) (hp.symm.trans g)

theorem line_transitive [Nonempty E] (s : D.Simple) (t : D.EdgeTransitive) :
    D.line.VertexTransitive := by
  intro i j
  obtain ⟨p,h⟩ := (EdgeSimilar.via s i j).mp (t i j)
  exact ⟨⟨edgeAction s p,fun u v =>
      D.line_arc.trans (((edgeAction_edge s p u v).2.2).trans D.line_arc.symm)⟩,h⟩

end DGraph

namespace Circulant
variable [NeZero n]
open scoped Fin.NatCast

theorem rotation (S : Finset (Fin n)) (i j : Fin n) :
    let π := (⟨Equiv.addLeft (1 : Fin n),translate S 1⟩ : (directed S).pointGroup)
    (π ^ (j-i).val).val i = j := by
  let p : (directed S).pointGroup := ⟨Equiv.addLeft 1,translate S 1⟩
  have f (k : ℕ) : (p ^ k).val i = k+i := by
    induction k with
    | zero => change i = _;simp
    | succ k ih =>
      rw [pow_succ',relGroup_mul,ih,Nat.cast_succ]
      change (1 : Fin n) + (↑k+i) = _
      abel
  change (p ^ _).val i = _
  rw [f,Fin.cast_val_eq_self,sub_add_cancel]

def shiftRow (n : ℕ) [NeZero n] (k : Fin n) := (List.finRange n).map (fun x => (x+k).val)

theorem shiftRow_get (k i : Fin n) :
    (shiftRow n k)[i.val]'(by simp [shiftRow]) = (i+k).val := by simp [shiftRow]

end Circulant

end
end Xu
