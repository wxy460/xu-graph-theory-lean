import XuGraph.Chapter03.SolidMotions

namespace Xu.Space
open UGraph
noncomputable section
variable {V E F W J K : Type*} {G : UGraph V E} {D : UGraph F E} {H : UGraph W J} {L : UGraph K J}

structure Surface (G : UGraph V E) (D : UGraph F E) where
  X : V → Vec
  U : E → Vec
  N : F → Vec
  midpoint : ∀ e x y, G.ends e = s(x,y) → X x + X y = (2:ℝ) • U e
  distinctX : Function.Injective X
  distinctU : Function.Injective U
  distinctN : Function.Injective N
  support : ∀ v u, dot (X v) (N u) ≤ 1 ∧ (dot (X v) (N u) = 1 ↔ On G D v u)

def Surface.Regular (r : Surface G D) : Prop :=
  ∀ a b : UGraph.Flag G D, ∃ i : G.Iso G, ∃ j : D.Iso D,
    i.edge = j.edge ∧ i.vertex a.v = b.v ∧ i.edge a.i = b.i ∧ j.vertex a.u = b.u ∧
    ∃ T : Vec ≃ₗ[ℝ] Vec, Orthogonal T ∧ (∀ x, T (r.X x) = r.X (i.vertex x)) ∧
      (∀ e, T (r.U e) = r.U (i.edge e)) ∧ ∀ u, T (r.N u) = r.N (j.vertex u)

theorem motion_of_iso [Fintype V] [Fintype W] [Fintype F] [Fintype K] [Fintype E] [Fintype J]
    {h k : ℕ} (r : Model G D) (s : Model H L) (w : G.FlagPair D h k) (z : H.FlagPair L h k)
    (u : 3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5) (i : G.Iso H) (j : D.Iso L) (m : i.edge = j.edge) :
    ∃ T : Vec ≃ₗ[ℝ] Vec, Orthogonal T ∧ (∀ x, T (r.X x) = s.X (i.vertex x)) ∧
      (∀ e, T (r.U e) = s.U (i.edge e)) ∧ ∀ u, T (r.N u) = s.N (j.vertex u) := by
  obtain ⟨a⟩ := w.inhabited
  obtain ⟨T,t,o⟩ := (r.frame w).motion (s.frame z) _ (commutes w z i j m) u a (w.all a)
  refine ⟨T,t,fun x => ?_,fun e => (o ⟨_,e,_,FlagPair.top G e,FlagPair.top D e⟩).2.1,fun f => ?_⟩
  · obtain ⟨b,rfl⟩ := w.onto_vertex x
    exact (o b).1
  obtain ⟨b,rfl⟩ := w.onto_face f
  exact (o b).2.2

theorem iso_degree [DecidableEq V] [Fintype E] (p : G.Iso G) (v : V) :
    G.degree (p.vertex v) = G.degree v := by
  rw [degree,degree,← Equiv.sum_comp p.edge]
  apply Finset.sum_congr rfl
  intro e _
  rw [p.map_ends,← G.at_pair,Sym2.map_mk]
  simp [UGraph.multiplicity]

variable [Fintype V] [Fintype E] [DecidableEq V] {R : G.PlaneGraph} {h k : ℕ}

def Model.surface (p : R.Plato h k) (r : Model G R.dual) : Surface G R.dual where
  X := r.X
  U := r.U
  N := r.N
  midpoint _ _ _ m := (p.midpoint r m).1
  distinctX := r.distinctX
  distinctU := r.distinctU
  distinctN := r.distinctN
  support := r.support

theorem Model.regular (p : R.Plato h k) (r : Model G R.dual) : (r.surface p).Regular := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  intro a b
  obtain ⟨i,j,m,n,l,k⟩ := p.correspondence p a b
  exact ⟨i,j,m,n,l,k,motion_of_iso r r p.flag_pair p.flag_pair p.bounds i j m⟩

theorem from_positive [DecidableEq F] (D : UGraph F E) (x : F) (m : 0 < D.degree x) :
    ∃ e, D.Inc e x := by
  by_contra! h
  have z : D.degree x = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have t := h e
    rw [Inc,← D.at_pair,Sym2.mem_iff] at t
    simp [← D.at_pair,UGraph.multiplicity];grind
  omega

theorem Surface.Regular.plato {r : Surface G R.dual} (a : r.Regular) (p : R.Polyhedral) :
    ∃ h k, R.Plato h k := by
  classical
  have x (v : V) : ∃ i : UGraph.Flag G R.dual, i.v = v := by
    obtain ⟨e,t⟩ := from_positive G v (by have := p.vertex v;omega)
    exact ⟨⟨v,e,_,t,FlagPair.top R.dual e⟩,rfl⟩
  have y (u : R.Face) : ∃ i : UGraph.Flag G R.dual, i.u = u := by
    obtain ⟨e,t⟩ := from_positive R.dual u (by rw [R.dual_degree];have := p.face u;omega)
    exact ⟨⟨_,e,u,FlagPair.top G e,t⟩,rfl⟩
  obtain ⟨z,_⟩ := x G.vertices.some
  refine ⟨R.faceDegree z.u,G.degree z.v,p,fun v => ?_,fun u => ?_⟩
  · obtain ⟨b,rfl⟩ := x v
    obtain ⟨i,_,_,d,_⟩ := a z b
    rw [← d,iso_degree]
  obtain ⟨b,rfl⟩ := y u
  obtain ⟨_,j,_,_,_,d,_⟩ := a z b
  rw [← R.dual_degree,← d,iso_degree,R.dual_degree]

end
end Xu.Space
