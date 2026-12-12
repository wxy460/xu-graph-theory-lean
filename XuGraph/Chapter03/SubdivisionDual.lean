import XuGraph.Chapter03.EvenSubdivision
import XuGraph.Chapter03.DualDrawing
import XuGraph.Chapter03.PlanarBlocks

namespace Xu.UGraph
open Finset Pieces
universe u
variable {V E : Type*} {G : UGraph V E}

def copied (G : UGraph V E) (S : Set E) : UGraph V (Pieces S) :=
  ⟨G.vertices,fun e => G.ends (original e)⟩

theorem HasDual.subdivide [Finite E] (d : G.HasDual) (S : Set E) :
    (G.subdivide S).HasDual := by
  classical
  letI := Fintype.ofFinite E
  obtain ⟨n,H,k⟩ := d
  refine ⟨n,H.copied S,dual_of_even ?_⟩
  intro A
  rw [G.even_parts S A]
  constructor
  · rintro ⟨C,h,a⟩
    obtain ⟨B,b⟩ := (k.even_cut C).mp h
    exact ⟨B,fun i => (a i).trans (b _)⟩
  rintro ⟨B,b⟩
  exact ⟨H.cutFin B,(k.even_cut _).mpr ⟨B,fun _ => H.mem_cutFin⟩,
    fun i => (b i).trans H.mem_cutFin.symm⟩

variable {A B C D : Type u} {K : UGraph A B} {L : UGraph C D}

theorem Subdivision.dual [Finite A] [Finite B] (q : K.Subdivision L) (d : K.HasDual) :
    Finite C ∧ Finite D ∧ L.HasDual := by
  induction q with
  | refl => exact ⟨inferInstance,inferInstance,d⟩
  | split _ S _ ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨inferInstance,inferInstance,h.subdivide S⟩
  | iso _ p ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨Finite.of_surjective _ p.some.vertex.surjective,
      Finite.of_surjective _ p.some.edge.surjective,(MinorOf.iso p.symm).has_dual h⟩

theorem Subdivision.dual_iff [Finite A] [Finite B] [Finite C] [Finite D] (q : K.Subdivision L) :
    L.HasDual ↔ K.HasDual := ⟨q.minor.has_dual,fun d => (q.dual d).2.2⟩

def HasGeometricDual (G : UGraph V E) [Finite V] [Finite E] :=
  ∃ R : G.PlaneGraph, R.dual.Planar

theorem geometric_iff [Finite V] [Finite E] : G.HasGeometricDual ↔ G.Planar :=
  ⟨fun ⟨R,_⟩ => ⟨R⟩,fun ⟨R⟩ => ⟨R,R.dual_planar⟩⟩

theorem Subdivision.geometric [Finite A] [Finite B] [Finite C] [Finite D]
    (q : K.Subdivision L) : L.HasGeometricDual ↔ K.HasGeometricDual := by
  rw [geometric_iff,geometric_iff,q.planar_iff]

theorem geometric_components (G : UGraph V E) [Finite V] [Finite E] :
    G.HasGeometricDual ↔ ∀ x, (G.restrict (G.component x)).HasGeometricDual := by
  simp only [geometric_iff]
  exact G.planar_iff_components

end Xu.UGraph
