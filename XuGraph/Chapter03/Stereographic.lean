import XuGraph.Chapter03.Surfaces
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Connected

namespace Xu
open Set Metric Module
noncomputable section

abbrev TwoSphere := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem plane_rank : finrank ℝ ℂ = 2 := by simp

def compactifyPlane : OnePoint ℂ ≃ₜ TwoSphere :=
  onePointEquivSphereOfFinrankEq (by simp)

def northPole : TwoSphere := compactifyPlane OnePoint.infty

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

def planeCoordinates : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 2)) (F := ℂ) (by simp)).some.toHomeomorph

def projection (v : TwoSphere) : OpenPartialHomeomorph TwoSphere ℂ :=
  (stereographic' 2 v).trans planeCoordinates.toOpenPartialHomeomorph

theorem projection_source (v : TwoSphere) : (projection v).source = {v}ᶜ := by
  simp [projection,stereographic'_source]

theorem projection_target (v : TwoSphere) : (projection v).target = univ := by
  simp [projection,stereographic'_target]

theorem plane_punctures (S : Set ℂ) (h : S.Finite) : IsConnected Sᶜ :=
  (h.countable.isPathConnected_compl_of_one_lt_rank
    (one_lt_rank_of_one_lt_finrank (by rw [plane_rank];decide))).isConnected

theorem sphere_punctures (S : Set TwoSphere) (h : S.Finite) (ne : S.Nonempty) : IsConnected Sᶜ := by
  obtain ⟨v,m⟩ := ne
  let e := projection v
  have t : e.symm.source = univ := projection_target v
  have r : e.source = {v}ᶜ := projection_source v
  have p := h.preimage (e.symm.injOn.mono (show e.symm ⁻¹' S ⊆ e.symm.source by rw [t];simp))
  have sub : Sᶜ ⊆ e.source := by rw [r];exact compl_subset_compl.mpr (singleton_subset_iff.mpr m)
  have eq : e.symm '' (e.symm ⁻¹' S)ᶜ = Sᶜ := by
    refine Subset.antisymm (by rintro _ ⟨x,k,rfl⟩; exact k) (fun x hx => ?_)
    refine ⟨e x,?_,e.left_inv (sub hx)⟩
    change e.symm (e x) ∉ S
    rwa [e.left_inv (sub hx)]
  rw [← eq]
  exact (plane_punctures _ p).image e.symm (e.symm.continuousOn.mono (by rw [t];simp))

namespace UGraph
variable {V E : Type*} (G : UGraph V E)

def liftPlane (R : G.PlaneGraph) (v : TwoSphere) : G.Representation TwoSphere :=
  R.map (projection v).symm ((projection v).symm.continuousOn.mono (by
    change R.carrier ⊆ (projection v).target
    rw [projection_target];simp)) ((projection v).symm.injOn.mono (by
    change R.carrier ⊆ (projection v).target
    rw [projection_target];simp))

def projectSphere (R : G.Representation TwoSphere) (v : TwoSphere) (h : v ∉ R.carrier) :
    G.PlaneGraph :=
  R.map (projection v) ((projection v).continuousOn.mono (by
    rw [projection_source];exact subset_compl_singleton_iff.mpr h))
    ((projection v).injOn.mono (by
      rw [projection_source];exact subset_compl_singleton_iff.mpr h))

theorem sphere_iff_plane [Finite V] [Finite E] :
    G.Embeds TwoSphere ↔ G.Planar := by
  constructor
  · rintro ⟨R⟩
    obtain ⟨v,h⟩ := R.misses_point sphere_punctures
    exact ⟨G.projectSphere R v h⟩
  rintro ⟨R⟩
  exact ⟨G.liftPlane R northPole⟩

end UGraph
end
end Xu
