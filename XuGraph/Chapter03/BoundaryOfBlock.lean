import XuGraph.Chapter03.IncidentCycle

namespace Xu.UGraph.Representation
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Fintype V] [Fintype E]
  {C : Finset E} {U : R.Face} {e d : E} {x : V}

theorem cut_equal (f : R.Face → ℚ) (a : G.Inc e x) (l : ¬G.Loop e)
    (h : ∀ i, i ≠ e → G.Inc i x → f (R.firstFace i) = f (R.secondFace i)) :
    f (R.firstFace e) = f (R.secondFace e) := by
  let F := Finset.univ.filter (fun i => i = e ∨ ¬G.Inc i x)
  apply (R.potential_zero_iff f e).mp
  apply R.cut_not_single (R.facePotential f) (F := F) _ (by simp [F]) {x}
  · intro i m
    exact ⟨fun p => (Finset.mem_filter.mp m).2.resolve_right (not_not.mpr (cut_single_inc p)),
      fun t => t.symm ▸ a.in_cut l⟩
  intro i n
  simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,not_or,not_not] at n
  exact (R.potential_zero_iff f i).mpr (h i n.1 n.2)

theorem sides_project (n : e ∉ C) (b : e ∈ R.boundary U) :
    R.projection C (R.firstFace e) = R.projection C U ∧
    R.projection C (R.secondFace e) = R.projection C U := by
  rcases (R.sides e U).mp b with rfl|rfl
  · exact ⟨rfl,(R.projection_same n).symm⟩
  exact ⟨R.projection_same n,rfl⟩

theorem blocked_side (l : ∀ i, ¬ G.Loop i) (h : G.Joined (univ \ {x}))
    (c : Chain.CycleEdges G.step C) (m : ∀ i ∈ C, i ∈ R.boundary U)
    (a : e ∈ C) (i : G.Inc e x) (b : d ∉ C) (j : G.Inc d x) :
    R.projection C (R.firstFace d) ≠ R.projection C U := by
  intro eq
  obtain ⟨D,p,t,w,k⟩ := incident_cycle h i j (l e) (l d) (fun u => b (u ▸ a))
  let f := fun W : R.Face =>
    if R.projection C W ≠ R.projection C U ∧ R.projection D W ≠ R.projection D U
      then (1 : ℚ) else 0
  have r : f (R.firstFace e) = f (R.secondFace e) := by
    apply R.cut_equal f i (l e)
    intro y z u
    by_cases s : y ∈ D
    · obtain rfl := (k y s u).resolve_left z
      simp only [f,← R.projection_same b,eq,ne_eq,not_true_eq_false,false_and,ite_false]
    by_cases q : y ∈ C
    · obtain ⟨v,g⟩ := R.sides_project s (m _ q)
      simp only [f,v,g,ne_eq,not_true_eq_false,and_false,ite_false]
    simp only [f,R.projection_same s,R.projection_same q]
  have v := (R.projection_diff c e).mpr a
  have u := (R.projection_diff p e).mpr t
  rcases (R.sides e U).mp (m _ a) with rfl|rfl
  · simp [f,v.symm,u.symm] at r
  simp [f,v,u] at r

theorem clear_side (l : ∀ i, ¬G.Loop i) (h : G.Robust univ)
    (c : Chain.CycleEdges G.step C) (m : ∀ i ∈ C, i ∈ R.boundary U)
    (d : E) (n : d ∉ C) : R.projection C (R.firstFace d) ≠ R.projection C U := by
  let P := fun v => ∀ f, f ∉ C → G.Inc f v →
    R.projection C (R.firstFace f) ≠ R.projection C U
  have start (e : E) (t : e ∈ C) (v : V) (i : G.Inc e v) : P v :=
    fun _ b j => R.blocked_side l (h.2.2 v) c m t i b j
  have step (x y : V) (a : G.Adj x y) (p : P x) : P y := by
    by_cases q : ∃ e ∈ C, G.Inc e y
    · obtain ⟨e,t,i⟩ := q
      exact start e t y i
    obtain ⟨e,r⟩ := a
    have ex : G.Inc e x := by simp [Inc,r]
    have ey : G.Inc e y := by simp [Inc,r]
    have s : ∀ e, ¬ (G.onEdges C).Inc e y := fun e t => q ⟨_,e.property,t⟩
    intro f _ j
    have z : R.projection C (R.firstFace e) = R.projection C (R.firstFace f) :=
      (R.onEdges C).isolated_face s
        (closure_mono (R.in_projection C _) (R.touches_of_inc (R.first_mem e) ey))
        (closure_mono (R.in_projection C _) (R.touches_of_inc (R.first_mem f) j))
    rw [← z]
    exact p _ (fun t => q ⟨e,t,ey⟩) ex
  obtain ⟨e,t⟩ := c.nonempty
  have p := h.2.1 P (fun u _ v _ a => ⟨step u v a,step v u (G.adj_symm a)⟩)
    _ trivial _ trivial (start e t _ (G.ends e).out_fst_mem) d n (G.ends d).out_fst_mem
  exact p

theorem boundary_exact (l : ∀ i, ¬G.Loop i) (h : G.Robust univ)
    (c : Chain.CycleEdges G.step C) (m : ∀ i ∈ C, i ∈ R.boundary U) (e : E) :
    e ∈ R.boundary U ↔ e ∈ C :=
  ⟨fun a => by_contra (fun n => R.clear_side l h c m _ n (R.sides_project n a).1),m e⟩

theorem block_boundary_cycle (l : ∀ i, ¬G.Loop i) (h : G.Robust univ)
    (n : 2 ≤ R.faceCount) (U : R.Face) : Chain.CycleEdges G.step (R.boundary U).toFinset := by
  obtain ⟨C,b,c⟩ := R.boundary_cycle n U
  have m (i : E) (t : i ∈ C) : i ∈ R.boundary U := Set.mem_toFinset.mp (b t)
  have r : (R.boundary U).toFinset = C := by
    ext i
    rw [Set.mem_toFinset,R.boundary_exact l h c m]
  rwa [r]

end
end Xu.UGraph.Representation
