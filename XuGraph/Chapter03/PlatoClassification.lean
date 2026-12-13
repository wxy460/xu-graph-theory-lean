import XuGraph.Chapter03.FlagEquivalence
import XuGraph.Chapter03.PolyTetrahedron
import XuGraph.Chapter03.PolyCube
import XuGraph.Chapter03.PolyOctahedron
import XuGraph.Chapter03.PolyDodecahedron
import XuGraph.Chapter03.PolyIcosahedron

namespace Xu

namespace Solid
open Grid
noncomputable section

def h (s : Solid) := s.signature.1
def k (s : Solid) := s.signature.2.1
def v (s : Solid) := s.signature.2.2.1
def e (s : Solid) := s.signature.2.2.2.1
def f (s : Solid) := s.signature.2.2.2.2

theorem face_vertex {s t : Solid} (a : s.h = t.h) (b : s.k = t.k) : s = t := by
  cases s <;> cases t <;> simp_all [h,k,signature]

theorem order_size {s t : Solid} (a : s.v = t.v) (b : s.e = t.e) : s = t := by
  cases s <;> cases t <;> simp_all [v,e,signature]

instance (s : Solid) : NeZero s.v := ⟨by cases s <;> decide⟩

def model : (s : Solid) → UGraph (Fin s.v) (Fin s.e)
  | .tetrahedron => graph polyTetrahedronE
  | .cube => graph polyCubeE
  | .octahedron => graph polyOctahedronE
  | .dodecahedron => graph polyDodecahedronE
  | .icosahedron => graph polyIcosahedronE

def plane : (s : Solid) → s.model.PlaneGraph
  | .tetrahedron => drawing polyTetrahedronOK
  | .cube => drawing polyCubeOK
  | .octahedron => drawing polyOctahedronOK
  | .dodecahedron => drawing polyDodecahedronOK
  | .icosahedron => drawing polyIcosahedronOK

theorem realized (s : Solid) :
    s.plane.Plato s.h s.k ∧ s.signature = (s.h,s.k,s.model.order,s.model.size,s.plane.faceCount) := by
  cases s
  · exact polyTetrahedronRealized
  · exact polyCubeRealized
  · exact polyOctahedronRealized
  · exact polyDodecahedronRealized
  · exact polyIcosahedronRealized

theorem distinct_models {s t : Solid} (p : s.model.Isomorphic t.model) : s = t := by
  obtain ⟨i⟩ := p
  exact order_size (by simpa using Fintype.card_congr i.vertex)
    (by simpa using Fintype.card_congr i.edge)

end
end Solid

namespace UGraph.Representation
variable {V E W J : Type*} {G : UGraph V E} {H : UGraph W J} [Fintype V] [Fintype E]
  [Fintype W] [Fintype J] [DecidableEq V] [DecidableEq W] {R : G.PlaneGraph} {T : H.PlaneGraph}
  {h k : ℕ}

theorem Plato.correspondence (p : R.Plato h k) (q : T.Plato h k)
    (a : G.Flag R.dual) (b : H.Flag T.dual) :
    ∃ i : G.Iso H, ∃ j : R.dual.Iso T.dual, i.edge = j.edge ∧ i.vertex a.v = b.v ∧
      i.edge a.i = b.i ∧ j.vertex a.u = b.u := by
  letI := R.faces_finite
  letI := T.faces_finite
  letI := Fintype.ofFinite R.Face
  letI := Fintype.ofFinite T.Face
  obtain ⟨s,d,_⟩ := p.classify
  obtain ⟨t,u,_⟩ := q.classify
  have m : s = t := Solid.face_vertex (by rw [Solid.h,Solid.h,d,u]) (by rw [Solid.k,Solid.k,d,u])
  subst t
  exact p.flag_pair.correspondence q.flag_pair s d rfl (congrArg (fun x => x.2.2.2.1) (u.symm.trans d)) a b

theorem Plato.isomorphic (p : R.Plato h k) (q : T.Plato h k) : G.Isomorphic H := by
  obtain ⟨i,_⟩ := p.correspondence q p.flag_pair.inhabited.some q.flag_pair.inhabited.some
  exact ⟨i⟩

theorem Plato.five (p : R.Plato h k) : ∃! s : Solid, G.Isomorphic s.model := by
  obtain ⟨s,d,_⟩ := p.classify
  have q := s.realized.1
  rw [Solid.h,Solid.k,d] at q
  refine ⟨s,p.isomorphic q,?_⟩
  intro t u
  obtain ⟨i⟩ := u
  obtain ⟨j⟩ := p.isomorphic q
  exact Solid.order_size (by simpa using Fintype.card_congr (i.vertex.symm.trans j.vertex))
    (by simpa using Fintype.card_congr (i.edge.symm.trans j.edge))

end UGraph.Representation
end Xu
