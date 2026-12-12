import XuGraph.Chapter03.PlaneDensity

namespace Xu
open Metric Set unitInterval Topology Bornology
noncomputable section

def turnOver (p z : ℂ) := (z-p)⁻¹
theorem turnOver_inj (p : ℂ) : Function.Injective (turnOver p) :=
  fun _ _ h => sub_left_inj.mp (inv_injective h)

theorem turnOver_cont {p z : ℂ} (h : z ≠ p) : ContinuousAt (turnOver p) z :=
  (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr h)

theorem turnOver_unbounded {S : Set ℂ} {p : ℂ} (a : p ∉ S) (h : p ∈ closure S) :
    ¬IsBounded (turnOver p '' S) := by
  intro b
  obtain ⟨r,k⟩ := b.subset_ball 0
  obtain ⟨w,u,m⟩ := Metric.mem_closure_iff.mp h (max r 1)⁻¹ (by positivity)
  have d : 0 < dist p w := dist_pos.mpr (fun eq => a (eq.symm ▸ u))
  have l := mem_ball.mp (k (mem_image_of_mem _ u))
  rw [dist_zero_right,turnOver,norm_inv,← dist_eq_norm,dist_comm] at l
  exact (lt_irrefl _ ((l.trans_le (le_max_left _ _)).trans
    (by simpa using one_div_lt_one_div_of_lt d m)))

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) (U : R.Face)

def turned : G.PlaneGraph :=
  R.map (turnOver U.anchor)
    (fun z h => (turnOver_cont (z := z) (p := U.anchor) (fun e => U.anchor_out (e ▸ h))).continuousWithinAt)
    (turnOver_inj _).injOn

theorem turned_carrier : (R.turned U).carrier = turnOver U.anchor '' R.carrier :=
  R.carrier_map _ _ _

variable [Finite V] [Finite E]

theorem turned_outside {z : ℂ} (n : z ≠ U.anchor) (u : z ∈ U.points) :
    turnOver U.anchor z ∈ (R.turned U).exterior.points := by
  obtain ⟨q,i,a⟩ := (ArcJoin.inside U.connected.isPreconnected (U.isOpen R.compact.isClosed)
    U.anchor_mem u).take n.symm
  let S := q '' Ioi (0 : I)
  have near : U.anchor ∈ closure S := by
    apply q.continuous.continuousOn.image_closure
    exact ⟨0,by rw [closure_Ioi' (show (Ioi (0 : I)).Nonempty from ⟨1,mem_Ioi.mpr zero_lt_one⟩)];exact self_mem_Ici,
      q.source⟩
  have ne : U.anchor ∉ S := by
    rintro ⟨t,h,e⟩
    exact (show (0 : I) < t from h).ne' (i (e.trans q.source.symm))
  have c := (isPreconnected_Ioi.image q q.continuous.continuousOn).image (turnOver U.anchor)
    (show ContinuousOn (turnOver U.anchor) S from
      fun x h => (turnOver_cont (p := U.anchor) (z := x) (fun e => ne (e ▸ h))).continuousWithinAt)
  have b : turnOver U.anchor '' S ⊆ (R.turned U).carrierᶜ := by
    rintro _ ⟨x,⟨t,_,rfl⟩,rfl⟩ m
    rw [turned_carrier] at m
    obtain ⟨y,h,r⟩ := m
    exact U.outside (a (mem_range_self t)) (turnOver_inj _ r ▸ h)
  have k : turnOver U.anchor z ∈ turnOver U.anchor '' S :=
    mem_image_of_mem _ ⟨1,mem_Ioi.mpr zero_lt_one,q.target⟩
  let W := Region.atPoint (b k)
  have l : ¬ IsBounded W.points := fun g => turnOver_unbounded ne near
    (g.subset (W.maximal c b k (Region.contains _)))
  have eq := (R.turned U).exterior_unique.unique (y₁ := W) l (R.turned U).exterior_spec
  rw [← eq]
  exact Region.contains _

theorem turned_boundary {z : ℂ} (v : z ∈ R.carrier) (m : z ∈ closure U.points) :
    turnOver U.anchor z ∈ closure (R.turned U).exterior.points := by
  have n : z ≠ U.anchor := fun e => U.anchor_out (e ▸ v)
  exact (turnOver_cont n).continuousWithinAt.mem_closure
    (isOpen_compl_singleton.inter_closure ⟨n,m⟩) (fun _ a => R.turned_outside U a.1 a.2)

include R in
theorem exterior_vertex (x : V) : ∃ T : G.PlaneGraph, T.touches T.exterior x := by
  obtain ⟨F,h⟩ := R.touches_some x
  exact ⟨R.turned F,R.turned_boundary F (R.vertex_mem x) h⟩

include R in
theorem exterior_edge (e : E) : ∃ T : G.PlaneGraph, e ∈ T.boundary T.exterior := by
  obtain ⟨F,t,a,b⟩ := R.incident_exists e
  refine ⟨R.turned F,t,a,R.turned_boundary F (R.edge_mem e t) b.1,?_⟩
  exact fun m => (R.turned F).exterior.outside (interior_subset m) ((R.turned F).edge_mem e t)

end UGraph.Representation
end
end Xu
