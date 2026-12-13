import XuGraph.Chapter06.CubicCuts
import XuGraph.Chapter06.CubicColors

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

namespace Tait

theorem no_bridge [Fintype E] (a : G.KEdgeConnected 2) (e : E) : ¬G.Bridge e := by
  intro b
  obtain ⟨S,q⟩ := G.bridge_cut b
  obtain ⟨u,s,v,t,_⟩ := (show e ∈ G.cut S by rw [q];rfl)
  haveI : Nontrivial V := ⟨u,v,fun p => t (p ▸ s)⟩
  have h := G.k_edge_iff.mp a S ⟨u,s⟩ ⟨v,t⟩
  have y : G.cutFin S = {e} := by ext;rw [G.mem_cutFin,q];simp
  rw [y,Finset.card_singleton] at h
  omega

theorem dual_two [Fintype V] [Fintype E] (R : G.PlaneGraph)
    (m : G.MaximalPlanar) (n : 4 ≤ G.order) : R.dual.KEdgeConnected 2 := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  haveI : Nontrivial R.Face := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    change 1 < R.dual.order
    rw [R.dual_order]
    have a := R.euler (R.maximal_connected m)
    have b := m.edges (by omega)
    omega
  apply R.dual.k_edge_iff.mpr
  intro S a b
  obtain ⟨e,t⟩ := R.dual.connected_iff_cut.mp R.dual_connected S a b
  exact (by decide : 2 ≤ 3).trans (R.dual_cut_lower m.1 S ⟨e,R.dual.mem_cutFin.mpr t⟩)

def FourFaces := ∀ {X A : Type} [Fintype X] [Fintype A] {H : UGraph X A}
    (R : H.PlaneGraph), R.faceChi ≤ 4

def FourPoints := ∀ {X A : Type} [Fintype X] [Fintype A] (H : UGraph X A),
    H.Planar → H.Loopless → H.Colorable 4

def CubicEdges := ∀ {X A : Type} [Fintype X] [Fintype A] [DecidableEq X] (H : UGraph X A),
    H.Simple → H.Planar → H.Cubic → H.KEdgeConnected 2 → H.chiEdge = 3

theorem to_edges (h : FourFaces) : CubicEdges := by
  rintro X A _ _ _ H s ⟨R⟩ c t
  exact (equivalence R s.1 c (no_bridge t)).mp (h R)

theorem from_dual [Fintype V] [Fintype E] [DecidableEq E] (R : G.PlaneGraph)
    [DecidableEq R.Face] (l : R.dual.Loopless) (c : R.dual.Cubic) :
    G.Colorable 4 ↔ R.dual.chiEdge = 3 := by
  rw [edge_three l c,cubic_cover l c,four_cuts]
  simp only [R.dual_cut_even]

def ThreeEdges := ∀ {X A : Type} [Fintype X] [Fintype A] [DecidableEq X] (H : UGraph X A),
    H.Simple → H.Planar → H.Cubic → H.ThreeConnected → H.chiEdge = 3

theorem three_to_two [Fintype V] [Fintype E] [DecidableEq V] (a : G.ThreeConnected) :
    G.KEdgeConnected 2 :=
  (by decide : 2 ≤ 3).trans ((show 3 ≤ G.vertexConnectivity from G.three_connected.mpr a).trans
    G.whitney_bounds.1)

theorem restrict_three (h : CubicEdges) : ThreeEdges :=
  fun H s p c t => h H s p c (three_to_two t)

theorem simple_four (h : ThreeEdges) {X A : Type} [Fintype X] [Fintype A]
    {H : UGraph X A} (s : H.Simple) (p : H.Planar) : H.Colorable 4 := by
  by_cases small : H.order ≤ 4
  · exact (Loopless.order_colorable (G := H) s.1).mono small
  obtain ⟨_,B,K,i,m,j,u⟩ := (triangulates_iff s p).mpr (by omega)
  letI := Fintype.ofFinite B
  obtain ⟨R⟩ := m.2.1
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have n : 4 ≤ K.order := (lt_of_not_ge small).le
  obtain ⟨l,c,_⟩ := R.dual_triangulation m n
  have a := h R.dual l R.dual_planar c (dual_three R m n)
  exact ((from_dual R l.1 c).mpr a).pull id fun _ _ ⟨e,d⟩ => ⟨j e,(u e).trans d⟩

theorem from_three (h : ThreeEdges) : FourPoints := by
  intro X A _ _ H p l
  letI := Fintype.ofFinite {z : Sym2 X // z ∈ range H.ends ∧ ¬z.IsDiag}
  have r := simple_four h H.simpleCore_simple (H.simpleCore_minor.planar p)
  exact r.pull id fun x y a => (H.simpleCore_adj x y).mpr ⟨a,l.ne a⟩

theorem to_points (h : CubicEdges) : FourPoints := from_three (restrict_three h)

theorem to_faces (h : FourPoints) : FourFaces := by
  intro X A _ _ H R
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  letI := Fintype.ofFinite {z : Sym2 R.Face // z ∈ range R.dual.ends ∧ ¬z.IsDiag}
  exact R.face_le.mpr (R.face_colorable.mpr (h R.dual.simpleCore
    (R.dual.simpleCore_minor.planar R.dual_planar) R.dual.simpleCore_simple.1))

theorem tait : FourFaces ↔ CubicEdges := ⟨to_edges,fun h => to_faces (to_points h)⟩

theorem faces_points : FourFaces ↔ FourPoints := ⟨fun h => to_points (to_edges h),to_faces⟩

theorem tait_three : FourFaces ↔ ThreeEdges :=
  ⟨fun h => restrict_three (to_edges h),fun h => to_faces (from_three h)⟩

def CubicFaces := ∀ {X A : Type} [Fintype X] [Fintype A] [DecidableEq X]
    {H : UGraph X A} (R : H.PlaneGraph), H.Simple → H.Cubic → (∀ e, ¬H.Bridge e) → R.faceChi ≤ 4

theorem cubic_faces : FourFaces ↔ CubicFaces := by
  refine ⟨?_,fun h => tait.mpr ?_⟩
  · intro h X A _ _ _ H R _ _ _
    exact h R
  rintro X A _ _ _ H s ⟨R⟩ c b
  exact (equivalence R s.1 c (no_bridge b)).mp (h R s c (no_bridge b))

def HamiltonClaim := ∀ {X A : Type} [Fintype X] [Fintype A] [DecidableEq X] (H : UGraph X A),
    H.Simple → H.Planar → H.Cubic → H.ThreeConnected → H.Hamiltonian

theorem hamilton_implies_four (h : HamiltonClaim) : FourFaces := by
  apply tait_three.mpr
  intro X A _ _ _ H s p c t
  exact cubic_hamilton c s.1 (h H s p c t)

end Tait

end

end Xu.UGraph
