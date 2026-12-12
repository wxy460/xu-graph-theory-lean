import XuGraph.Chapter03.Grinberg

namespace Xu.UGraph
open Set Metric unitInterval
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {C : Finset E}

def Peripheral (G : UGraph V E) (C : Finset E) :=
  Chain.CycleEdges G.step C ∧ ∀ (α : Type) (f : E → α),
    (∀ e b v, (∀ i ∈ C, ¬ G.Inc i v) → G.Inc e v → G.Inc b v → f e = f b) →
    ∃ a, ∀ e ∉ C, f e = f a

namespace Representation
variable (R : G.PlaneGraph) [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem sphere_meets {U : R.Face} {x : V} (h : R.touches U x)
    {r : ℝ} (p : 0 < r) (b : r ≤ dist U.anchor (R.point x)) :
    ∃ z ∈ U.points, z ∈ sphere (R.point x) r := by
  obtain ⟨v,m,l⟩ := Metric.mem_closure_iff.mp h _ p
  obtain ⟨z,t,f⟩ := U.connected.isPreconnected.intermediate_value m U.anchor_mem
    (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist v (R.point x)) (dist U.anchor (R.point x))
      from ⟨((dist_comm _ _).trans_lt l).le,b⟩)
  exact ⟨z,t,mem_sphere.mpr f⟩

theorem isolated_face {x : V} (n : ∀ e, ¬G.Inc e x) {U W : R.Face}
    (u : R.touches U x) (w : R.touches W x) : U = W := by
  obtain ⟨D,h⟩ := R.vertex_disks
  have far (B : R.Face) : 0 < dist B.anchor (R.point x) :=
    dist_pos.mpr fun eq => B.anchor_out (eq.symm ▸ R.vertex_mem x)
  let r := min (D.r x) (min (dist U.anchor (R.point x)) (dist W.anchor (R.point x)))
  have p : 0 < r := lt_min (D.pos x) (lt_min (far U) (far W))
  have b : r ≤ D.r x := min_le_left _ _
  obtain ⟨v,j,m⟩ := R.sphere_meets u p ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨z,k,a⟩ := R.sphere_meets w p ((min_le_right _ _).trans (min_le_right _ _))
  have s : sphere (R.point x) r ⊆ R.carrierᶜ := by
    intro t mt ht
    have d := mem_sphere.mp mt
    have t' := mem_closedBall.mpr (d.trans_le b)
    rcases ht with ⟨y,rfl⟩|e
    · have ne : x ≠ y := by
        rintro rfl
        exact p.ne ((dist_self _).symm.trans d)
      exact disjoint_left.mp (D.separate x y ne) t' (mem_closedBall_self (D.pos y).le)
    obtain ⟨e,he⟩ := mem_iUnion.mp e
    have l := n e
    rw [Inc,← R.endpoints,Sym2.mem_iff,not_or] at l
    exact disjoint_left.mp (h e x l.1 l.2) he t'
  have pc := isPreconnected_sphere (E := ℂ)
    (Module.one_lt_rank_of_one_lt_finrank (by rw [plane_rank];decide)) (R.point x) r
  exact U.eq_of_mem W (U.maximal pc s m j a) k

theorem at_peripheral (p : G.Peripheral C) :
    ∃ W : (R.onEdges C).Face, R.sideEdges W = ∅ := by
  obtain ⟨a,eq⟩ := p.2 (R.onEdges C).Face (fun e => R.projection C (R.firstFace e)) (by
    intro e b v n m k
    apply (R.onEdges C).isolated_face (x := v) (fun i => n _ i.property)
    · exact closure_mono (R.in_projection C _) (R.touches_of_inc (R.first_mem e) m)
    exact closure_mono (R.in_projection C _) (R.touches_of_inc (R.first_mem b) k))
  obtain ⟨W,d,_⟩ := (Nat.card_eq_two_iff' (R.projection C (R.firstFace a))).mp (R.cycle_regions p.1)
  refine ⟨W,Finset.eq_empty_of_forall_notMem fun e he => ?_⟩
  have k := (Finset.mem_filter.mp he).2
  exact d (k.2.symm.trans (eq e k.1))

theorem peripheral_face (p : G.Peripheral C) :
    ∃ U : R.Face, (∀ e, e ∈ R.boundary U ↔ e ∈ C) ∧ R.faceDegree U = C.card := by
  obtain ⟨W,k⟩ := R.at_peripheral p
  obtain ⟨U,u⟩ := R.projection_surj C W
  have unique (A : R.Face) (a : R.projection C A = W) : A = U := by
    have b : R.sideEdges W ⊆ C := by rw [k];simp
    have m := R.side_unchanged (T := C) (by rfl) b a
    have r := R.side_unchanged (T := C) (by rfl) b u
    rw [a] at m
    rw [u] at r
    exact Region.ext (m.trans r.symm)
  have inc (e : E) : R.incidence U e = if e ∈ C then 1 else 0 := by
    letI := R.faces_finite
    letI := Fintype.ofFinite R.Face
    have d : R.sideFaces W = {U} := by
      ext A
      simp only [sideFaces,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨unique _,fun l => l.symm ▸ u⟩
    simpa [d,k] using R.side_incidence p.1 W e
  refine ⟨U,fun e => ?_,?_⟩
  · rw [← R.incidence_pos,inc]
    by_cases a : e ∈ C <;> simp [a]
  rw [R.degree_count]
  simp only [inc,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]

end Representation
end
end Xu.UGraph
