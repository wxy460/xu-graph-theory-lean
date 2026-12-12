import XuGraph.Chapter03.HalfPlane
import XuGraph.Chapter03.Triangulation

namespace Xu.UGraph
open Set unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E}

namespace Representation
variable {X : Type*} [TopologicalSpace X] (R : G.Representation X) {x y : V}

def insertPath (p : Path (R.point x) (R.point y))
    (free : ∀ t ∈ Ioo (0 : I) 1, p t ∉ R.carrier)
    (inj : ∀ t ∈ Ioo (0 : I) 1, ∀ u, p t = p u → t = u) :
    (G.addEdge x y).Representation X where
  point := R.point
  first e := e.elim x R.first
  last e := e.elim y R.last
  endpoints
    | none => rfl
    | some e => R.endpoints e
  curve
    | none => p
    | some e => R.curve e
  avoids := by
    rintro (_|e) t h v a
    · exact free t h (show p t ∈ R.carrier by rw [show p t = R.point v from a];exact R.vertex_mem v)
    exact R.avoids e t h v a
  unique := by
    rintro (_|e) t h (_|d) u m
    · exact ⟨rfl,inj t h u m⟩
    · change p t = R.curve d u at m
      exact (free t h (m.symm ▸ R.edge_mem d u)).elim
    · change R.curve e t = p u at m
      rcases split_time u with rfl|rfl|k
      · exact (R.avoids _ _ h _ (m.trans p.source)).elim
      · exact (R.avoids _ _ h _ (m.trans p.target)).elim
      exact (free u k (m ▸ R.edge_mem e t)).elim
    exact (R.unique e t h d u m).imp_left (congrArg some)

end Representation

def loopCurve (t : I) : ℂ :=
  -(t.val : ℂ)*(1-t.val) + (t.val : ℂ)*(1-t.val)*t.val*Complex.I

theorem loop_re (t : I) : (loopCurve t).re = -(t.val*(1-t.val)) := by
  simp [loopCurve]

theorem loop_im (t : I) : (loopCurve t).im = t.val*(1-t.val)*t.val := by
  simp [loopCurve]

theorem loop_left {t : I} (h : t ∈ Ioo (0 : I) 1) : (loopCurve t).re < 0 := by
  rw [loop_re]
  exact neg_neg_of_pos (mul_pos h.1 (sub_pos.mpr (show t.val < 1 from h.2)))

theorem loop_inj (t : I) (h : t ∈ Ioo (0 : I) 1) (u : I) (e : loopCurve t = loopCurve u) :
    t = u := by
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  rw [loop_re,loop_re,neg_inj] at r
  rw [loop_im,loop_im,← r] at i
  have p := loop_left h
  rw [loop_re,neg_lt_zero] at p
  exact Subtype.ext (mul_left_cancel₀ p.ne' i)

theorem Planar.add_loop [Finite V] [Finite E] (p : G.Planar) (x : V) :
    (G.addEdge x x).Planar := by
  obtain ⟨R,k,b⟩ := p.some.right_half x
  let q : Path (R.point x) (R.point x) := ⟨⟨loopCurve,by unfold loopCurve;fun_prop⟩,
    by simp [loopCurve,k],by simp [loopCurve,k]⟩
  refine ⟨R.insertPath q ?_ loop_inj⟩
  intro t h m
  have a := loop_left h
  have n : loopCurve t ≠ 0 := by intro e;rw [e,Complex.zero_re] at a;exact lt_irrefl _ a
  exact (b _ m n).not_ge a.le

theorem Planar.add_parallel [Fintype V] [Fintype E] (p : G.Planar) (l : ∀ e, ¬G.Loop e)
    {x y : V} (a : G.Adj x y) : (G.addEdge x y).Planar := by
  obtain ⟨R⟩ := p
  obtain ⟨e,k⟩ := a
  obtain ⟨U,h⟩ := R.incident_exists e
  have n : x ≠ y := by intro eq;apply l e;rwa [Loop,k,Sym2.mk_isDiag_iff]
  exact R.add_at l n U (R.touches_of_inc h (by rw [Inc,k];simp))
    (R.touches_of_inc h (by rw [Inc,k];simp))

end
end Xu.UGraph
