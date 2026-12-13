import XuGraph.Chapter03.SpaceTetrahedron
import XuGraph.Chapter03.SpaceCube
import XuGraph.Chapter03.SpaceOctahedron
import XuGraph.Chapter03.SpaceDodecahedron
import XuGraph.Chapter03.SpaceIcosahedron

namespace Xu
open Space

theorem Solid.spatial (s : Solid) : Nonempty (Model s.model s.plane.dual) := by
  cases s
  · exact ⟨(Grid.polyTetrahedronSpace (Grid.drawing Grid.polyTetrahedronOK)).choose⟩
  · exact ⟨(Grid.polyCubeSpace (Grid.drawing Grid.polyCubeOK)).choose⟩
  · exact ⟨(Grid.polyOctahedronSpace (Grid.drawing Grid.polyOctahedronOK)).choose⟩
  · exact ⟨(Grid.polyDodecahedronSpace (Grid.drawing Grid.polyDodecahedronOK)).choose⟩
  · exact ⟨(Grid.polyIcosahedronSpace (Grid.drawing Grid.polyIcosahedronOK)).choose⟩

noncomputable def Solid.standard (s : Solid) : Model s.model s.plane.dual := s.spatial.some

namespace UGraph.Representation
variable {V E W J : Type*} {G : UGraph V E} {H : UGraph W J} [Fintype V] [Fintype E]
  [Fintype W] [Fintype J] [DecidableEq V] [DecidableEq W] {R : G.PlaneGraph} {T : H.PlaneGraph}
  {h k : ℕ}

theorem Plato.rigid (p : R.Plato h k) (q : T.Plato h k)
    (r : Model G R.dual) (s : Model H T.dual) (a : G.Flag R.dual) (b : H.Flag T.dual) :
    ∃ i : G.Iso H, ∃ j : R.dual.Iso T.dual, i.edge = j.edge ∧ i.vertex a.v = b.v ∧
      i.edge a.i = b.i ∧ j.vertex a.u = b.u ∧ ∀ x y,
      sqDist (r.X x) (r.X y) = sqDist (s.X (i.vertex x)) (s.X (i.vertex y)) := by
  letI := R.faces_finite
  letI := T.faces_finite
  letI := Fintype.ofFinite R.Face
  letI := Fintype.ofFinite T.Face
  obtain ⟨i,j,m,l,t,u⟩ := p.correspondence q a b
  exact ⟨i,j,m,l,t,u,normalized r s p.flag_pair q.flag_pair p.bounds i j m⟩

theorem Plato.transitive (p : R.Plato h k) (r : Model G R.dual) (a b : G.Flag R.dual) :
    ∃ i : G.Iso G, ∃ j : R.dual.Iso R.dual, i.edge = j.edge ∧ i.vertex a.v = b.v ∧
      i.edge a.i = b.i ∧ j.vertex a.u = b.u ∧ ∀ x y,
      sqDist (r.X x) (r.X y) = sqDist (r.X (i.vertex x)) (r.X (i.vertex y)) :=
  p.rigid p r r a b

theorem Plato.midpoint (p : R.Plato h k) (r : Model G R.dual)
    {e : E} {x y : V} (m : G.ends e = s(x,y)) :
    r.X x + r.X y = (2:ℝ) • r.U e ∧ sqDist (r.X x) (r.X y) = 4 * (r.A-1) := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  let w := p.flag_pair
  let a : G.Flag R.dual := ⟨x,e,_,by simp [Inc,m],FlagPair.top R.dual e⟩
  let b : G.Flag R.dual := ⟨y,e,_,by simp [Inc,m],FlagPair.top R.dual e⟩
  have d : y ≠ x := fun l => p.1.1.1 e (by rw [Loop,m,Sym2.mk_isDiag_iff,l])
  have f := (w.either 0 a b ⟨rfl,rfl⟩).resolve_left (fun t => d (congrArg Flag.v t))
  have g : r.X y = (2:ℝ) • r.U e - r.X x :=
    (congrArg (fun c : G.Flag R.dual => r.X c.v) f).trans ((r.frame w).changeX a)
  have k' := r.xu e x (by simp [Inc,m])
  constructor
  · rw [g,add_sub_cancel]
  unfold sqDist
  rw [g]
  simp only [subL,subR,scaleR,scaleL,r.normX,r.normU,comm (r.U e) (r.X x),k']
  ring

theorem Plato.five_spatial (p : R.Plato h k) (r : Model G R.dual) :
    ∃! s : Solid, ∃ i : G.Iso s.model, ∃ j : R.dual.Iso s.plane.dual, i.edge = j.edge ∧
      ∀ x y, sqDist (r.X x) (r.X y) = sqDist (s.standard.X (i.vertex x)) (s.standard.X (i.vertex y)) := by
  obtain ⟨s,d,_⟩ := p.classify
  have q := s.realized.1
  rw [Solid.h,Solid.k,d] at q
  obtain ⟨i,j,l,_,_,_,t⟩ := p.rigid q r s.standard p.flag_pair.inhabited.some q.flag_pair.inhabited.some
  refine ⟨s,⟨i,j,l,t⟩,?_⟩
  rintro z ⟨y,_⟩
  exact p.five.unique ⟨y⟩ ⟨i⟩

end UGraph.Representation
end Xu
