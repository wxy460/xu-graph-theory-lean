import XuGraph.Chapter03.FaceDifferences

namespace Xu.UGraph.Representation
open Set Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)
  [Fintype E] (L : R.EdgeClasses →ₗ[ℚ] ℚ)

theorem edge_expansion (v : E → ℚ) :
    L (R.gradient.range.mkQ v) = ∑ e, v e * L (R.unitClass e) := by
  have a : (∑ i, v i • Pi.basisFun ℚ E i) = v := by
    simpa using (Pi.basisFun ℚ E).sum_repr v
  conv => lhs;rw [← a]
  simp only [map_sum,map_smul,Pi.basisFun_apply,unitClass,smul_eq_mul]

theorem cut_sum (S : Set V) :
    (∑ e, R.gradient (indicator S) e * L (R.unitClass e)) = 0 := by
  rw [← R.edge_expansion]
  have h : R.gradient.range.mkQ (R.gradient (indicator S)) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨_,rfl⟩
  rw [h,map_zero]

theorem cut_not_single {F : Finset E} (s : ∀ i, i ∉ F → L (R.unitClass i) = 0)
    {e : E} (m : e ∈ F) (S : Set V) (h : ∀ i ∈ F, i ∈ G.cut S ↔ i = e) :
    L (R.unitClass e) = 0 := by
  have a := R.cut_sum L S
  rw [Finset.sum_eq_single_of_mem e (mem_univ _) (fun i _ ne => ?_)] at a
  · exact (mul_eq_zero.mp a).resolve_left ((R.gradient_cut S e).mpr ((h e m).mpr rfl))
  by_cases k : i ∈ F
  · have n : R.gradient (indicator S) i = 0 :=
      not_not.mp (mt (R.gradient_cut S i).mp (mt (h i k).mp ne))
    rw [n,zero_mul]
  rw [s i k,mul_zero]

theorem support_cycle {F : Finset E} (n : L ≠ 0)
    (s : ∀ i, i ∉ F → L (R.unitClass i) = 0) :
    ∃ C ⊆ F, Chain.CycleEdges G.step C := by
  by_contra! h
  have g := G.forest_on_iff.mp (G.forest_no_cycle.mpr h)
  have z (i : E) : L (R.unitClass i) = 0 := by
    by_cases k : i ∈ F
    · obtain ⟨S,m⟩ := g i k
      exact R.cut_not_single L s k S m
    exact s i k
  apply n
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := R.gradient.range.mkQ_surjective v
  rw [R.edge_expansion]
  simp [z]

variable [Finite V]

theorem potential_cycle {F : Finset E} (f : R.Face → ℚ) {U W : R.Face}
    (d : f U ≠ f W) (s : ∀ i, i ∉ F → f (R.firstFace i) = f (R.secondFace i)) :
    ∃ C ⊆ F, Chain.CycleEdges G.step C := by
  apply R.support_cycle (R.facePotential f) _ (fun i n => (R.potential_zero_iff _ _).mpr (s i n))
  intro z
  have a := R.evaluate_index f U
  have b := R.evaluate_index f W
  rw [z,LinearMap.zero_apply] at a b
  exact d (sub_left_inj.mp (a.symm.trans b))

theorem boundary_cycle (h : 2 ≤ R.faceCount) (U : R.Face) :
    ∃ C ⊆ (R.boundary U).toFinset, Chain.CycleEdges G.step C := by
  letI := R.faces_finite
  have ne : ∃ W : R.Face, W ≠ U := by
    by_contra! no
    have one : R.faceCount = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => (no a).trans (no b).symm⟩,⟨U⟩⟩
    omega
  obtain ⟨W,n⟩ := ne
  refine R.potential_cycle (Pi.single U 1) (U := U) (W := W) (by simp [n]) ?_
  intro i k
  rw [Set.mem_toFinset,R.sides,not_or] at k
  simp [Ne.symm k.1,Ne.symm k.2]

theorem boundary_length (h : 2 ≤ R.faceCount) (U : R.Face) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length ≤ R.faceDegree U ∧
      ∀ e ∈ p.edges, e ∈ R.boundary U := by
  obtain ⟨C,m,x,p,c,d⟩ := R.boundary_cycle h U
  have all : ∀ e ∈ p.edges, e ∈ R.boundary U :=
    fun i hi => Set.mem_toFinset.mp (m ((d i).mpr hi))
  have eq : C = p.edges.toFinset := by ext i;rw [List.mem_toFinset,d]
  have b := Finset.card_le_card m
  rw [eq,List.toFinset_card_of_nodup c.2.2,← Set.ncard_eq_toFinset_card'] at b
  exact ⟨x,p,c,b.trans (R.boundary_le U),all⟩

theorem girth_le_degree (h : 2 ≤ R.faceCount) (U : R.Face) :
    Chain.girth G.step ≤ R.faceDegree U := by
  obtain ⟨x,p,c,b,_⟩ := R.boundary_length h U
  exact le_trans (Chain.girth_le ⟨x,p,c,rfl⟩) (ENat.coe_le_coe.mpr b)

end
end Xu.UGraph.Representation
