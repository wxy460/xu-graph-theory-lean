import XuGraph.Chapter03.DoubleDual
import XuGraph.Chapter03.Polygon
import XuGraph.Chapter02.TreeDistances

namespace Xu
open Set
noncomputable section

theorem Region.relabel {K L : Set ℂ} (h : K = L) :
    ∃ f : Region K ≃ Region L, ∀ U, (f U).points = U.points := by
  subst L;exact ⟨Equiv.refl _,fun _ => rfl⟩

namespace UGraph
variable {V W E F : Type*} {G : UGraph V E} {H : UGraph W F}

theorem Iso.draw_dual [Finite V] [Finite W] [Finite E] [Finite F] (j : G.Iso H) (R : H.PlaneGraph) :
    ∃ A : G.PlaneGraph, A.dual.Isomorphic R.dual := by
  have m : G.Preserves H j.vertex.toEmbedding j.edge.toEmbedding := fun e => (j.map_ends e).symm
  let A := R.pull m
  have a : A.carrier = R.carrier := by
    apply Subset.antisymm
    · rintro _ (⟨x,rfl⟩|u)
      · exact R.vertex_mem (j.vertex x)
      obtain ⟨e,t,rfl⟩ := mem_iUnion.mp u
      exact R.edge_mem (j.edge e) t
    rintro _ (⟨x,rfl⟩|u)
    · obtain ⟨v,rfl⟩ := j.vertex.surjective x
      exact A.vertex_mem v
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp u
    obtain ⟨d,rfl⟩ := j.edge.surjective e
    exact A.edge_mem d t
  obtain ⟨f,t⟩ := Region.relabel a
  refine ⟨A,⟨f,j.edge,fun e => Sym2.ext ?_⟩⟩
  intro U
  obtain ⟨Y,rfl⟩ := f.surjective U
  rw [Sym2.mem_map]
  simp only [f.injective.eq_iff,exists_eq_right]
  change R.dual.Inc (j.edge e) (f Y) ↔ A.dual.Inc e Y
  rw [R.dual_inc,A.dual_inc]
  change (∃ u ∈ Ioo (0 : unitInterval) 1, R.curve (j.edge e) u ∈ frontier (f Y).points) ↔ _
  rw [t];rfl

theorem forest_dual_iso [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (R : G.PlaneGraph) (A : H.PlaneGraph) (g : G.Forest) (h : H.Forest)
    (s : G.size = H.size) : R.dual.Isomorphic A.dual := by
  letI := R.faces_finite
  letI := A.faces_finite
  letI := Fintype.ofFinite R.Face
  letI := Fintype.ofFinite A.Face
  have b : Fintype.card R.Face = Fintype.card A.Face := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact (forest_one_region R g).trans (forest_one_region A h).symm
  letI := (Nat.card_eq_one_iff_unique.mp (forest_one_region A h)).1
  refine ⟨⟨Fintype.equivOfCardEq b,Fintype.equivOfCardEq s,fun e => ?_⟩⟩
  exact Subsingleton.elim _ _

end UGraph

namespace TreeDeletion
open UGraph

theorem dual_redraw (R : (host.onEdges line).PlaneGraph) [Finite R.Face] :
    ∃ A : R.dual.PlaneGraph, A.dual.diameter = 2 ∧ ¬(host.onEdges line).Isomorphic A.dual := by
  obtain ⟨B⟩ := forest_planar trees.2.2
  letI := B.faces_finite
  obtain ⟨C,c⟩ := B.double_iff.mpr trees.2.1
  obtain ⟨j⟩ := forest_dual_iso R B trees.1.2 trees.2.2 (by decide)
  obtain ⟨A,h⟩ := j.draw_dual C
  have d := (iso_diameter h).trans ((iso_diameter c).symm.trans diameters.2)
  exact ⟨A,d,fun q => counterexample.2.2.2.2
    ((iso_diameter q).trans (d.trans diameters.2.symm))⟩

end TreeDeletion
end
end Xu
