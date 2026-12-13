import XuGraph.Chapter03.RegularSurface

namespace Xu.Space
open UGraph
noncomputable section

theorem positive_self {x : Vec} (m : x ≠ 0) : 0 < dot x x := by
  have t : 0 ≤ dot x x := by
    unfold dot
    nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]
  exact t.lt_of_ne (fun e => m (definite e.symm))

variable {V E F : Type*} {G : UGraph V E} {D : UGraph F E} {r : Surface G D}
  {h k : ℕ} [Fintype E] (w : G.FlagPair D h k)

omit [Fintype E] in
theorem Surface.un (r : Surface G D) (e : E) (u : F) (m : D.Inc e u) :
    dot (r.U e) (r.N u) = 1 := by
  have t := congrArg (fun x => dot x (r.N u)) (r.midpoint e _ _ (G.at_pair e).symm)
  have a := (r.support _ _).2.mpr ⟨e,FlagPair.top G e,m⟩
  have b := (r.support (G.finishAt e) u).2.mpr ⟨e,by simp [Inc,← G.at_pair],m⟩
  simp only [addL,scaleL,a,b] at t
  linarith

omit [Fintype E] in
theorem Surface.xu (r : Surface G D) {A : ℝ} (a : ∀ x, dot (r.X x) (r.X x) = A)
    (e : E) (v : V) (m : G.Inc e v) : dot (r.X v) (r.U e) = dot (r.U e) (r.U e) := by
  obtain ⟨x,p⟩ := m.other_end
  have t := r.midpoint _ _ _ p
  have f := congrArg (fun z => dot z (r.X v)) t
  have g := congrArg (fun z => dot z (r.X x)) t
  have l := congrArg (fun z => dot z (r.U e)) t
  simp only [addL,scaleL,comm (r.U e) (r.X v),comm (r.U e) (r.X x),
    comm (r.X x) (r.X v),a] at f g l
  linarith

include w

theorem Surface.Regular.spheres (p : r.Regular) : ∃ A u B : ℝ, 0 < u ∧
    (∀ x, dot (r.X x) (r.X x) = A) ∧ (∀ e, dot (r.U e) (r.U e) = u) ∧
    ∀ f, dot (r.N f) (r.N f) = B := by
  obtain ⟨z⟩ := w.inhabited
  refine ⟨dot (r.X z.v) (r.X z.v),_,dot (r.N z.u) (r.N z.u),positive_self (x := r.U z.i) ?_,?_,?_,?_⟩
  · intro m
    have t := r.un _ _ z.right
    rw [m,zeroL] at t
    exact zero_ne_one t
  · intro v
    obtain ⟨b,rfl⟩ := w.onto_vertex v
    obtain ⟨i,_,_,d,_,_,T,m,t,_⟩ := p z b
    rw [← d,← t,m]
  · intro e
    let b : UGraph.Flag G D := ⟨_,e,_,FlagPair.top G e,FlagPair.top D e⟩
    obtain ⟨i,_,_,_,d,_,T,m,_,t,_⟩ := p z b
    change i.edge z.i = e at d
    rw [← d,← t,m]
  intro u
  obtain ⟨b,rfl⟩ := w.onto_face u
  obtain ⟨_,j,_,_,_,d,T,m,_,_,t⟩ := p z b
  rw [← d,← t,m]

theorem Surface.vertex_radius {A u : ℝ} (a : ∀ x, dot (r.X x) (r.X x) = A)
    (b : ∀ e, dot (r.U e) (r.U e) = u) : u < A := by
  obtain ⟨z⟩ := w.inhabited
  obtain ⟨x,t⟩ := z.left.other_end
  have m : r.X z.v - r.U z.i ≠ 0 := by
    intro m
    have l := r.midpoint _ _ _ t
    rw [two_smul,← sub_eq_zero.mp m] at l
    exact w.noLoop z.i (by rw [Loop,t,Sym2.mk_isDiag_iff];exact (r.distinctX (add_left_cancel l)).symm)
  have j := positive_self m
  rw [subL,subR,subR,comm (r.U z.i) (r.X z.v),r.xu a _ _ z.left,a,b] at j
  linarith

theorem Surface.face_radius {B u : ℝ} (d : 0 < u) (b : ∀ e, dot (r.U e) (r.U e) = u)
    (c : ∀ f, dot (r.N f) (r.N f) = B) : 1 < u * B := by
  by_contra! l
  obtain ⟨z⟩ := w.inhabited
  have m (f) (k : D.Inc z.i f) : r.U z.i = u • r.N f := by
    apply sub_eq_zero.mp
    by_contra t
    have a := positive_self t
    simp only [subL,subR,scaleR,scaleL,comm (r.N f) (r.U z.i),r.un _ _ k,b,c] at a
    linarith [mul_le_mul_of_nonneg_left l d.le]
  obtain ⟨f,t⟩ := z.right.other_end
  have eq := (m z.u z.right).symm.trans (m f (by simp [Inc,t]))
  exact w.noLoop' z.i (by rw [Loop,t,Sym2.mk_isDiag_iff]
                          exact r.distinctN (smul_right_injective _ d.ne' eq))

theorem Surface.Regular.rescale (p : r.Regular) :
    ∃ s : Model G D, ∃ t : ℝ, 0 < t ∧ (∀ x, s.X x = t⁻¹ • r.X x) ∧
      (∀ e, s.U e = t⁻¹ • r.U e) ∧ ∀ f, s.N f = t • r.N f := by
  obtain ⟨A,u,B,d,a,b,c⟩ := p.spheres w
  let t := Real.sqrt u
  have eq : t*t = u := Real.mul_self_sqrt d.le
  have h : 0 < t := Real.sqrt_pos.mpr d
  have x (x y : Vec) : dot (t⁻¹ • x) (t⁻¹ • y) = dot x y / u := by
    rw [scaleL,scaleR,← mul_assoc,← mul_inv,eq,div_eq_mul_inv,mul_comm]
  have y (x y : Vec) : dot (t⁻¹ • x) (t • y) = dot x y := by
    rw [scaleL,scaleR,inv_mul_cancel_left₀ h.ne']
  refine ⟨⟨fun x => t⁻¹ • r.X x,fun e => t⁻¹ • r.U e,fun f => t • r.N f,A/u,u*B,
    (one_lt_div d).mpr (Surface.vertex_radius w a b),Surface.face_radius w d b c,?_,?_,?_,
    ?_,?_,?_,(smul_right_injective _ (inv_ne_zero h.ne')).comp r.distinctX,
    (smul_right_injective _ (inv_ne_zero h.ne')).comp r.distinctU,
    (smul_right_injective _ h.ne').comp r.distinctN⟩,t,h,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro v;rw [x,a]
  · intro e;rw [x,b,div_self d.ne']
  · intro f;rw [scaleL,scaleR,← mul_assoc,eq,c]
  · intro e v l;rw [x,r.xu a _ _ l,b,div_self d.ne']
  · intro e f l;rw [y,r.un _ _ l]
  intro v f;rw [y];exact r.support v f

end
end Xu.Space
