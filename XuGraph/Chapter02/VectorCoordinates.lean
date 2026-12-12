import XuGraph.Chapter02.FundamentalVectors

namespace Xu.DGraph
open Matrix Finset
variable {V E : Type*} (D : DGraph V E) [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {F : Finset E} (h : D.underlying.SpanningForest F)

theorem cycle_cut_product : D.cycleMatrix h * (D.bondMatrix h)ᵀ = 0 := by
  ext j i
  change (D.cycleMatrix h).row j ⬝ᵥ (D.bondMatrix h).row i = 0
  rw [dotProduct_comm]
  exact D.orthogonal (D.bond_rows h i).1 (D.cycle_rows h j).1

theorem opposite_blocks :
    columnsOn (D.cycleMatrix h) F = -(columnsOn (D.bondMatrix h) Fᶜ)ᵀ ∧
    columnsOn (D.bondMatrix h) Fᶜ = -(columnsOn (D.cycleMatrix h) F)ᵀ :=
  (D.bond_identity h).opposite (D.cycle_identity h)
    (fun i j => D.orthogonal (D.bond_rows h i).1 (D.cycle_rows h j).1)

theorem bond_expansion {g : E → ℝ} (m : D.CutVector g) :
    (fun i : F => g i.val) ᵥ* D.bondMatrix h = g :=
  (D.bond_identity h).expand (D.bond_basis h) (D.mem_cutSpace.mpr m)

theorem cycle_expansion {f : E → ℝ} (m : D.CycleVector f) :
    (fun j : ↥(Fᶜ : Finset E) => f j.val) ᵥ* D.cycleMatrix h = f :=
  (D.cycle_identity h).expand (D.cycle_basis h) (D.mem_cycleSpace.mpr m)

theorem bond_coefficients (c : F → ℝ) {g : E → ℝ} (e : c ᵥ* D.bondMatrix h = g) :
    ∀ i : F, c i = g i.val := (D.bond_identity h).coefficients c e

theorem cycle_coefficients (c : ↥(Fᶜ : Finset E) → ℝ) {f : E → ℝ} (e : c ᵥ* D.cycleMatrix h = f) :
    ∀ j : ↥(Fᶜ : Finset E), c j = f j.val := (D.cycle_identity h).coefficients c e

include h

theorem bond_determined {f g : E → ℝ} (a : D.CutVector f) (b : D.CutVector g)
    (same : ∀ e ∈ F, f e = g e) : f = g :=
  (D.bond_identity h).determines (D.bond_basis h) (D.mem_cutSpace.mpr a)
    (D.mem_cutSpace.mpr b) same

theorem cycle_determined {f g : E → ℝ} (a : D.CycleVector f) (b : D.CycleVector g)
    (same : ∀ e ∉ F, f e = g e) : f = g :=
  (D.cycle_identity h).determines (D.cycle_basis h) (D.mem_cycleSpace.mpr a)
    (D.mem_cycleSpace.mpr b) (fun e m => same e (mem_compl.mp m))

theorem extend_cut (c : F → ℝ) :
    ∃! g, D.CutVector g ∧ ∀ i : F, g i.val = c i := by
  have m : D.CutVector (c ᵥ* D.bondMatrix h) := by
    rw [← D.mem_cutSpace,← (D.bond_basis h).2,Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c,(vecMul_eq_sum c _).symm⟩
  refine ⟨_,⟨m,(D.bond_identity h).recover c⟩,fun g a => ?_⟩
  exact D.bond_determined h a.1 m fun e k =>
    (a.2 ⟨e,k⟩).trans ((D.bond_identity h).recover c ⟨e,k⟩).symm

theorem extend_cycle (c : ↥(Fᶜ : Finset E) → ℝ) :
    ∃! f, D.CycleVector f ∧ ∀ j : ↥(Fᶜ : Finset E), f j.val = c j := by
  have m : D.CycleVector (c ᵥ* D.cycleMatrix h) := by
    rw [← D.mem_cycleSpace,← (D.cycle_basis h).2,Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c,(vecMul_eq_sum c _).symm⟩
  refine ⟨_,⟨m,(D.cycle_identity h).recover c⟩,fun f a => ?_⟩
  exact D.cycle_determined h a.1 m fun e k =>
    (a.2 ⟨e,mem_compl.mpr k⟩).trans ((D.cycle_identity h).recover c ⟨e,mem_compl.mpr k⟩).symm

omit h in
theorem zero_on_cycles {g : E → ℝ} :
    D.CutVector g ↔ ∀ x, ∀ p : D.underlying.Walk x x, p.IsCycle → g ⬝ᵥ D.signedWalk p = 0 := by
  refine ⟨fun m _ p _ => D.orthogonal (D.mem_cutSpace.mpr m) (D.closed_vector p),?_⟩
  intro z
  obtain ⟨T,t⟩ := D.underlying.spanning_forest_exists
  rw [← D.mem_cutSpace,D.cut_orthogonal]
  intro f m
  rw [← D.cycle_expansion t (D.mem_cycleSpace.mp m),vecMul_eq_sum,dotProduct_sum]
  apply sum_eq_zero
  intro i _
  have e : g ⬝ᵥ (D.cycleMatrix t).row i = 0 := by
    obtain ⟨_,_,_,_,_,x,p,h,q|q⟩ := D.cycle_rows t i
    · rw [q,z x p h]
    rw [q,dotProduct_neg,z x p h,neg_zero]
  rw [Matrix.row_def] at e
  rw [dotProduct_smul,e,smul_zero]

end Xu.DGraph
