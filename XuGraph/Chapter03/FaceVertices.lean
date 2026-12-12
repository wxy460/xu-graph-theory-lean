import XuGraph.Chapter03.PlaneSubgraph

namespace Xu.UGraph.Representation
open Set Metric unitInterval Topology
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)
  {U : R.Face} {x y : V}

theorem incident_point {e : E} (i : G.Inc e x) :
    R.point x ∈ range (R.curve e) := by
  rw [Inc,← R.endpoints,Sym2.mem_iff] at i
  rcases i with rfl|rfl
  · exact (R.curve e).source_mem_range
  exact (R.curve e).target_mem_range

theorem hit_sphere (a : G.Adj x y) {r : ℝ} (p : 0 < r) (h : r ≤ dist (R.point y) (R.point x)) :
    (sphere (R.point x) r ∩ R.carrier).Nonempty := by
  obtain ⟨e,t⟩ := a
  have u : R.point x ∈ range (R.curve e) := R.incident_point (by rw [Inc,t];simp)
  have v : R.point y ∈ range (R.curve e) := R.incident_point (by rw [Inc,t];simp)
  obtain ⟨z,⟨i,rfl⟩,l⟩ := (isPreconnected_range (R.curve e).continuous).intermediate_value u v
    (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist (R.point x) (R.point x)) (dist (R.point y) (R.point x)) from
      ⟨by rw [dist_self];exact p.le,h⟩)
  exact ⟨_,mem_sphere.mpr l,R.edge_mem e i⟩

variable [Finite V] [Finite E]

theorem edge_at_touch (a : R.touches U x) (n : x ≠ y) (b : G.Adj x y) :
    ∃ e ∈ R.boundary U, G.Inc e x := by
  obtain ⟨D,h⟩ := R.vertex_disks
  obtain ⟨z,m,c⟩ := Metric.mem_closure_iff.mp a _ (D.pos x)
  let r := dist z (R.point x)
  have pos : 0 < r := dist_pos.mpr fun eq => U.outside m (eq.symm ▸ R.vertex_mem x)
  have small : r < D.r x := (dist_comm _ _).trans_lt c
  have far (v : V) (ne : x ≠ v) : r < dist (R.point v) (R.point x) :=
    small.trans (lt_of_not_ge fun k => disjoint_left.mp (D.separate x v ne)
      (mem_closedBall.mpr k) (mem_closedBall_self (D.pos v).le))
  obtain ⟨w,j,u⟩ := R.hit_sphere b pos (far y n).le
  have sp : z ∈ sphere (R.point x) r := mem_sphere.mpr rfl
  have pc := isPreconnected_sphere (E := ℂ)
    (Module.one_lt_rank_of_one_lt_finrank (by rw [plane_rank];decide)) (R.point x) r
  have touch : ∃ t ∈ sphere (R.point x) r, t ∈ frontier U.points := by
    by_contra! no
    apply U.outside (pc.subset_of_closure_inter_subset (U.isOpen R.compact.isClosed)
      ⟨z,sp,m⟩ _ j) u
    rintro t ⟨v,k⟩
    exact interior_subset (by_contra fun q => no t k ⟨v,q⟩)
  obtain ⟨t,on,hb⟩ := touch
  have nv : t ∉ range R.point := by
    rintro ⟨v,rfl⟩
    by_cases l : x = v
    · subst v
      exact pos.ne ((dist_self _).symm.trans (mem_sphere.mp on))
    exact (far v l).ne' (mem_sphere.mp on)
  obtain ⟨e,s,rfl⟩ := mem_iUnion.mp ((U.border R.compact.isClosed hb).resolve_left nv)
  have i : s ∈ Ioo (0 : I) 1 := by
    rcases split_time s with rfl|rfl|f
    · exact (nv ⟨_,(R.curve e).source.symm⟩).elim
    · exact (nv ⟨_,(R.curve e).target.symm⟩).elim
    exact f
  refine ⟨e,⟨s,i,hb⟩,?_⟩
  rw [Inc,← R.endpoints,Sym2.mem_iff]
  by_contra no
  exact disjoint_left.mp (h e x (not_or.mp no).1 (not_or.mp no).2)
    (mem_range_self s) (mem_closedBall.mpr ((mem_sphere.mp on).trans_le small.le))

theorem cover_four [Fintype V] (s : G.Simple) (n : G.order = 4)
    (all : ∀ v, R.touches U v) (c : G.Complete) : False := by
  classical
  letI := Fintype.ofFinite E
  have k := complete_edge_number c
  rw [n] at k
  have edges : G.size + 6 = 3 * G.order := by omega
  have f := ((R.all_three_iff s (by omega)).mpr edges).2 U
  have a := R.faces_positive
  have b := R.euler_components
  have h := G.components_pos
  obtain ⟨x,p,t,l,m⟩ := R.boundary_length (by omega) U
  have low := G.simple_cycle_lower s p t
  have sub : p.edges.toFinset ⊆ (R.boundary U).toFinset :=
    fun _ e => Set.mem_toFinset.mpr (m _ (List.mem_toFinset.mp e))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup t.2.2,← Set.ncard_eq_toFinset_card']
    exact le_trans (R.boundary_le U) (show R.faceDegree U ≤ p.length from by omega))
  obtain ⟨y,out⟩ := t.outside (show p.length < G.order from by omega)
  have ne : y ≠ x := fun e => out (e.symm ▸ p.start_mem)
  obtain ⟨e,d,r⟩ := R.edge_at_touch (all y) ne (c.2 _ _ ne)
  have j : e ∈ p.edges := List.mem_toFinset.mp (eq.symm ▸ Set.mem_toFinset.mpr d)
  exact out (p.vertex_of_edge (ends := G.ends) (fun _ _ _ h => h) j r)

end
end Xu.UGraph.Representation
