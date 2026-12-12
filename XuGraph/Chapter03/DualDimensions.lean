import XuGraph.Chapter03.ThinDual
import XuGraph.Chapter03.PlaneExamples

namespace Xu.UGraph
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

theorem Iso.connected (f : G.Iso H) (h : G.Connected) : H.Connected := by
  intro a b
  obtain ⟨x,rfl⟩ := f.vertex.surjective a
  obtain ⟨y,rfl⟩ := f.vertex.surjective b
  exact Relation.ReflTransGen.lift f.vertex (fun _ _ => (f.adj _ _).mp) (h x y)

namespace Representation
variable (R : G.PlaneGraph) [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem connected_of_reverse [Finite W] [Fintype F] (T : H.PlaneGraph)
    (u : T.dual.Isomorphic G) : G.Connected := u.some.connected T.dual_connected

theorem reverse_requires_connected [Finite R.Face] (T : R.dual.PlaneGraph)
    (u : T.dual.Isomorphic G) : G.Connected := connected_of_reverse T u

theorem dual_space_equiv [Fintype R.Face] [DecidableEq V] [DecidableEq R.Face] (g : G.Connected)
    {D : DGraph V E} {K : DGraph R.Face E} (h : G.IsOrientation D) (j : R.dual.IsOrientation K) :
    Nonempty (K.cycleSpace ≃ₗ[ℝ] D.cutSpace) ∧ Nonempty (K.cutSpace ≃ₗ[ℝ] D.cycleSpace) := by
  have a := D.connected_iff_one.mp (D.connected_underlying.mpr
    (show D.underlying.Connected by rw [show D.underlying = G from h];exact g))
  have b := K.connected_iff_one.mp (K.connected_underlying.mpr
    (show K.underlying.Connected by rw [show K.underlying = R.dual from j];exact R.dual_connected))
  have o : D.order = G.order := rfl
  have z : K.order = R.faceCount := R.dual_order
  have w : D.size = G.size := rfl
  have u : K.size = G.size := rfl
  have e := R.euler g
  constructor
  · apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    rw [K.cycle_dimension,D.cut_dimension]
    omega
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [K.cut_dimension,D.cycle_dimension]
  omega

end Representation
end Xu.UGraph

namespace Xu.Grid
open UGraph

theorem isolate_dual_planar : (drawing isolateOK).dual.Planar := by
  letI := (drawing isolateOK).faces_finite
  letI := Fintype.ofFinite (drawing isolateOK).Face
  apply planar_small_order
  rw [(drawing isolateOK).dual_order,triangular_counterexample.2.2.2.1]
  decide

theorem no_reverse [Finite (drawing isolateOK).Face]
    (T : (drawing isolateOK).dual.PlaneGraph) :
    ¬T.dual.Isomorphic (graph isolateE) :=
  fun i => isolated ((drawing isolateOK).reverse_requires_connected T i)

end Xu.Grid
