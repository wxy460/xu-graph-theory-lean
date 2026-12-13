import XuGraph.Chapter06.FourEdges
import XuGraph.Chapter06.FaceFlow
import XuGraph.Chapter06.GrotzschTheorem
import XuGraph.Chapter03.HalfBridges

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace UGraph

theorem no_triangle_of_even [DecidableEq V] [DecidableEq E]
    (l : ∀ A : Finset E, G.EvenOn A → A.Nonempty → 4 ≤ A.card) : G.NoTriangle := by
  have t : G.Loopless := fun e u => by
    have b := l _ (even_single.mpr u) (singleton_nonempty _)
    simp at b
  intro x y z i j u
  have p := t.ne i
  have q := t.ne j
  have r := t.ne u
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  obtain ⟨c,u⟩ := u
  have ab : a ≠ b := by
    rintro rfl
    rcases Sym2.eq_iff.mp (i.symm.trans j) with w|w
    · exact r w.2
    exact q w.1
  have ac : a ≠ c := by
    rintro rfl
    rcases Sym2.eq_iff.mp (i.symm.trans u) with w|w
    · exact p w.1
    exact q w.1
  have bc : b ≠ c := by
    rintro rfl
    rcases Sym2.eq_iff.mp (j.symm.trans u) with w|w
    · exact p w.1
    exact q w.1
  have m : G.EvenOn {a,b,c} := by
    intro v
    rw [degreeOn,sum_insert (by simp [ab,ac]),sum_pair bc,i,j,u]
    simp only [multiplicity,Sym2.lift_mk,Nat.even_iff]
    omega
  have b := l _ m (insert_nonempty ..)
  simp [ab,ac,bc] at b

namespace Representation
variable [Fintype V] [Fintype E] (R : G.PlaneGraph)

theorem dual_no_triangle (q : G.KEdgeConnected 4) : R.dual.NoTriangle :=
  no_triangle_of_even fun A a => q.cut_lower ((R.dual_cut_even A).mpr a)

theorem face_three_of_four (q : G.KEdgeConnected 4) :
    R.faceChi ≤ 3 ∧ G.HasNZFlow 3 := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have u := (R.dual_color_flow (by decide : 0 < 3)).1.mp
    (grotzsch (R.dual_no_triangle q) R.dual_planar)
  exact ⟨((R.face_flow_all (by decide)).mp u).2,u⟩

end Representation

theorem Planar.three_flow [Fintype V] [Fintype E] (s : G.Planar) (q : G.KEdgeConnected 4) :
    G.HasNZFlow 3 := by
  obtain ⟨R⟩ := s
  exact (R.face_three_of_four q).2

end UGraph

end
end Xu
