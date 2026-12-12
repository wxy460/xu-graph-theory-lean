import XuGraph.Chapter03.MaximalPlanar

namespace Xu.UGraph.Representation
open Set Metric Topology unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]

theorem complement_dense : Dense R.carrierᶜ := by
  intro z
  refine _root_.mem_closure_iff.mpr fun U o h => ?_
  have n : ¬U ⊆ range R.point := fun u =>
    infinite_of_mem_nhds z (o.mem_nhds h) ((finite_range _).subset u)
  obtain ⟨w,u,a⟩ := not_subset.mp n
  by_cases m : w ∈ R.carrier
  · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp (m.resolve_left a)
    have i : t ∈ Ioo (0 : I) 1 := by
      rcases split_time t with rfl|rfl|k
      · exact (a ⟨_,(R.curve e).source.symm⟩).elim
      · exact (a ⟨_,(R.curve e).target.symm⟩).elim
      exact k
    have k : R.curve e t ∈ R.openArc e := ⟨t,i,rfl⟩
    obtain ⟨r,j,b⟩ := Metric.isOpen_iff.mp
      (o.inter (R.others_compact e).isClosed.isOpen_compl) _ ⟨u,R.arc_out e k⟩
    obtain ⟨p,l,d⟩ := R.no_disk e k j (b.trans inter_subset_right)
    exact ⟨p,(b l).1,d⟩
  exact ⟨w,u,m⟩

theorem faces_cover (z : ℂ) : ∃ U : R.Face, z ∈ closure U.points := by
  letI := R.faces_finite
  have h : R.carrierᶜ ⊆ ⋃ U : R.Face, U.points := fun _ a =>
    mem_iUnion.mpr ⟨Region.atPoint a,Region.contains a⟩
  have m := closure_mono h (R.complement_dense z)
  rw [closure_iUnion_of_finite] at m
  exact mem_iUnion.mp m

theorem touches_some (x : V) : ∃ U, R.touches U x := R.faces_cover (R.point x)

theorem parent_surjective {K : Set ℂ} (k : IsClosed K) (h : K ⊆ R.carrier) :
    Function.Surjective (fun U : R.Face => U.parent h) := by
  intro W
  obtain ⟨z,p,u⟩ := R.complement_dense.exists_mem_open (W.isOpen k) W.connected.nonempty
  exact ⟨Region.atPoint p,(Region.atPoint p).parent_eq h (Region.contains p) u⟩

end
end Xu.UGraph.Representation
