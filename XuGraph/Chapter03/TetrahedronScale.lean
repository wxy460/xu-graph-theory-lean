import XuGraph.Chapter03.Disphenoid

namespace Xu.Space.Disphenoid
open Grid
noncomputable section

def spin (p q : Bool) := turn (sign p) (sign q) (signed p) (signed q)

theorem spin_X (p q : Bool) (x : Golden.Point) :
    spin p q (stretch (Golden.scale (1,0) x)) = stretch (Golden.scale (1,0) (flip p q x)) := by
  rw [convert_flip]
  change rot _ _ _ = _
  simp [stretch,rot];ring

theorem spin_N (p q : Bool) (x : Golden.Point) :
    spin p q (flatten (Golden.scale (1,0) x)) = flatten (Golden.scale (1,0) (flip p q x)) := by
  rw [convert_flip]
  change rot _ _ _ = _
  simp [flatten,rot];ring

theorem different (R : (graph polyTetrahedronE).PlaneGraph) :
    ∃ r : Surface (graph polyTetrahedronE) R.dual, r.Separately ∧
      sqDist (r.X 0) (r.X 1) = 20 ∧ sqDist (r.X 0) (r.X 3) = 8 ∧
      ¬r.Regular ∧ ∀ s : Solid, ¬r.SimilarTo s := by
  obtain ⟨m,hx,hu,t,_,hn⟩ := polyTetrahedronSpace R
  let p := polyTetrahedronPlato R
  let r := (m.surface p).stretched
  have x (v) : r.X v = stretch (Golden.scale (1,0) (polyTetrahedronX v)) :=
    congrArg stretch (congrFun hx v)
  have u (e) : r.U e = stretch (Golden.scale (1,0) (polyTetrahedronU e)) :=
    congrArg stretch (congrFun hu e)
  have n (v) : r.N (t v) = flatten (Golden.scale (1,0) (polyTetrahedronN v)) :=
    congrArg flatten (hn v)
  have sym (a b : Bool) : r.Symmetry (spin a b) := by
    have z : Function.Involutive (spin a b) := twice (signed a) (signed b)
    refine ⟨orth _ _ (signed a) (signed b),onto_range _ _ z ?_,onto_range _ _ z ?_⟩
    · intro v
      obtain ⟨w,l⟩ := permute.1 a b v
      exact ⟨w,by rw [x,x,spin_X,l]⟩
    intro f
    obtain ⟨v,rfl⟩ := t.surjective f
    obtain ⟨w,l⟩ := permute.2.1 a b v
    exact ⟨t w,by rw [n,n,spin_N,l]⟩
  have d : dot (r.U 0) (r.U 0) ≠ dot (r.U 2) (r.U 2) := by
    rw [u,u]
    norm_num [polyTetrahedronU,dot,stretch,Golden.scale,Golden.point,Golden.read]
  have bad (s : Solid) (e : r.SimilarTo s) : False := by
    obtain ⟨i,_,_,T,o,b,_,_,k,_⟩ := e
    have w (j) : dot (r.U j) (r.U j) = b*b := by
      rw [← o,k,scaleL,scaleR]
      change b * (b * dot (s.standard.U _) (s.standard.U _)) = b*b
      rw [s.standard.normU,mul_one]
    exact d ((w 0).trans (w 2).symm)
  refine ⟨r,⟨?_,?_⟩,?_,?_,fun a => ?_,bad⟩
  · intro v w
    obtain ⟨a,b,f⟩ := permute.2.2.1 v w
    exact ⟨spin a b,sym a b,by rw [x,x,spin_X,f]⟩
  · intro f g
    obtain ⟨v,rfl⟩ := t.surjective f
    obtain ⟨w,rfl⟩ := t.surjective g
    obtain ⟨a,b,l⟩ := permute.2.2.2 v w
    exact ⟨spin a b,sym a b,by rw [n,n,spin_N,l]⟩
  · rw [x,x]
    norm_num [polyTetrahedronX,sqDist,dot,stretch,Golden.scale,Golden.point,Golden.read]
  · rw [x,x]
    norm_num [polyTetrahedronX,sqDist,dot,stretch,Golden.scale,Golden.point,Golden.read]
  obtain ⟨s,l,_⟩ := a.classify p.1
  exact bad s l

end
end Xu.Space.Disphenoid
