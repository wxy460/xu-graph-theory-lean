import XuGraph.Chapter03.CycleArms
import XuGraph.Chapter03.BranchFaces
import XuGraph.Chapter03.PlaneDegrees
import XuGraph.Chapter02.ForestPartition

namespace Xu.UGraph.Representation
open Set unitInterval
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)
  {U W : R.Face} {u v : V}

variable [Fintype V] [Fintype E]

abbrev rimGraph (U : R.Face) := G.onEdges (R.boundary U).toFinset

theorem rim_cycle (s : G.Simple) (r : G.Robust univ) (n : 3 ≤ G.order) (U : R.Face) :
    Chain.CycleEdges G.step (R.boundary U).toFinset :=
  R.block_boundary_cycle s.1 r (R.robust_faces s n r) U

omit [Fintype V] in
theorem rim_adj {a b : V} (h : (R.rimGraph U).Adj a b) :
    ∃ e ∈ R.boundary U, G.ends e = s(a,b) := by
  obtain ⟨e,k⟩ := h
  exact ⟨e.val,mem_toFinset.mp e.property,k⟩

theorem rim_touches {a b : V} (h : (R.rimGraph U).Adj a b) : R.touches U b := by
  obtain ⟨e,i,l⟩ := R.rim_adj h
  exact R.touches_of_inc i (by simp [Inc,l])

theorem rim_inc (r : G.Robust univ) (n : 3 ≤ G.order) (m : R.touches U u) :
    ∃ e ∈ (R.boundary U).toFinset, G.Inc e u := by
  obtain ⟨v,d,g⟩ := r.neighbor n u
  obtain ⟨e,i,l⟩ := R.edge_at_touch m d g
  exact ⟨e,mem_toFinset.mpr i,l⟩

theorem rim_two (s : G.Simple) (r : G.Robust univ) (n : 3 ≤ G.order) (m : R.touches U u) :
    {v | (R.rimGraph U).Adj u v}.ncard = 2 := by
  let C := (R.boundary U).toFinset
  obtain ⟨e,h,i⟩ := R.rim_inc r n m
  obtain ⟨v,b⟩ := i.other_end
  have p := (ncard_pos (toFinite _)).mpr (show {v | (R.rimGraph U).Adj u v}.Nonempty from
    ⟨v,⟨e,h⟩,b⟩)
  obtain ⟨d,k⟩ := G.cycle_degree (R.rim_cycle s r n U)
  have z := d u
  have a := k u
  rw [neighbor_count (simple_on s C),← G.degree_restrict_edges] at p ⊢
  change 0 < G.degreeOn C u at p
  change G.degreeOn C u = 2
  change Even (G.degreeOn C u) at z
  change G.degreeOn C u ≤ 2 at a
  obtain ⟨t,k⟩ := z
  omega

variable (x : V) (b : ∃ v, v ≠ x)

omit [Fintype V] [Fintype E] in
theorem off_spokes {z : ℂ} (m : z ∈ R.carrier)
    (k : z ∉ (R.restrict (G.offVertex x b)).carrier) :
    z = R.point x ∨ ∃ e, G.Inc e x ∧ z ∈ R.openArc e := by
  have atVertex (a : V) (e : z = R.point a) : z = R.point x := by
    by_cases d : a = x
    · exact d ▸ e
    exact (k (e.symm ▸ (R.restrict (G.offVertex x b)).vertex_mem ⟨a,d⟩)).elim
  rcases m with ⟨a,e⟩|m
  · exact .inl (atVertex a e.symm)
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp m
  rcases split_time t with rfl|rfl|p
  · exact .inl (atVertex _ (R.curve i).source)
  · exact .inl (atVertex _ (R.curve i).target)
  by_cases d : G.Inc i x
  · exact .inr ⟨i,d,_,p,rfl⟩
  have h : i ∈ (G.offVertex x b).edges := fun _ a j => d (j ▸ a)
  exact (k ((R.restrict _).edge_mem ⟨i,h⟩ _)).elim

variable {x b} {D : (R.restrict (G.offVertex x b)).Face}
  {a c : {v // v ≠ x}}

def Child (D : (R.restrict (G.offVertex x b)).Face) (W : R.Face) := W.points ⊆ D.points

theorem child_at (p : R.point x ∈ D.points) (m : R.Child D W) : R.touches W x :=
  R.touches_subface m (subset_closure p) (fun _ => R.off_spokes x b)

theorem child_arc (h : ((R.restrict (G.offVertex x b)).rimGraph D).Adj a c) :
    ∃ W : R.Face, R.Child D W ∧ R.touches W a.val ∧ R.touches W c.val := by
  obtain ⟨e,⟨t,i,l⟩,k⟩ := (R.restrict (G.offVertex x b)).rim_adj h
  obtain ⟨W,j,y⟩ := R.child_closure (R.restrict _).compact.isClosed (R.restrict_sub _) D l.1
  have w : e.val ∈ R.boundary W :=
    ⟨t,i,y,fun g => W.outside (interior_subset g) (R.edge_mem _ _)⟩
  have q : G.ends e.val = s(a.val,c.val) := by rw [← G.restrict_ends _ e,k];rfl
  exact ⟨W,j,R.touches_of_inc w (by simp [Inc,q]),R.touches_of_inc w (by simp [Inc,q])⟩

omit [Fintype V] in
theorem child_step (j : R.Child D W) (f : ¬G.Adj x a.val)
    {z : V} (k : (R.rimGraph W).Adj a.val z) :
    ∃ v : {t // t ≠ x}, ((R.restrict (G.offVertex x b)).rimGraph D).Adj a v ∧ v.val = z := by
  obtain ⟨e,⟨t,m,l⟩,r⟩ := R.rim_adj k
  have nz : z ≠ x := by rintro rfl;exact f (G.adj_symm ⟨e,r⟩)
  have g : e ∈ (G.offVertex x b).edges := by
    intro v p
    rw [Inc,r,Sym2.mem_iff] at p
    exact p.elim (fun o => o.symm ▸ a.property) (fun o => o.symm ▸ nz)
  let d : (G.offVertex x b).edges := ⟨e,g⟩
  have p : d ∈ (R.restrict _).boundary D := ⟨t,m,closure_mono j l.1,fun u =>
    D.outside (interior_subset u) ((R.restrict _).edge_mem d _)⟩
  refine ⟨⟨z,nz⟩,⟨⟨d,mem_toFinset.mpr p⟩,?_⟩,rfl⟩
  change (G.dropVertex x b).ends d = s(a,⟨z,nz⟩)
  apply Sym2.map.injective Subtype.val_injective
  exact (G.restrict_ends _ d).trans r

theorem child_follow (s : G.Simple) (r : G.Robust univ) (n : 3 ≤ G.order)
    (t : (G.dropVertex x b).Robust univ) (l : 3 ≤ (G.dropVertex x b).order)
    (j : R.Child D W) (h : R.touches W a.val) (f : ¬G.Adj x a.val)
    (k : ((R.restrict (G.offVertex x b)).rimGraph D).Adj a c) :
    R.touches W c.val := by
  let J := G.offVertex x b
  let B := R.restrict J
  let N := {z | (R.rimGraph W).Adj a.val z}
  let M := {w : J.verts | (B.rimGraph D).Adj a w}
  have sub : N ⊆ Subtype.val '' M := fun _ w => R.child_step j f w
  have size : M.ncard = 2 := B.rim_two (restrict_simple s J) t l
    (show B.touches D a from closure_mono j h)
  have eq : N = Subtype.val '' M := eq_of_subset_of_ncard_le sub (by
    rw [ncard_image_of_injective _ Subtype.val_injective,size]
    exact (R.rim_two s r n h).ge)
  exact R.rim_touches (U := W) (a := a.val) (show c.val ∈ N from eq.symm ▸ mem_image_of_mem _ k)

end
end Xu.UGraph.Representation
