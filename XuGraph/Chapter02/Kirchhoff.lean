import XuGraph.Chapter02.BasisCertificates
import XuGraph.Chapter02.TreeCounts

namespace Xu.DGraph
open Matrix Finset
variable {V E I : Type*} (D : DGraph V E) [Fintype E]

def KCL (w : E → ℝ) := ∀ x : V, D.outWeight w {x} - D.inWeight w {x} = 0

variable [DecidableEq V]

noncomputable def allCycles : Matrix (↥D.cycleSpace) E ℝ := Matrix.of fun v => v.val

omit [DecidableEq V] in
theorem kcl_vector {w : E → ℝ} : D.KCL w ↔ D.CycleVector w := by
  simp only [KCL,sub_eq_zero,CycleVector]

theorem kcl_matrix (w : E → ℝ) : D.KCL w ↔ D.realIncidence *ᵥ w = 0 := by
  simp only [KCL,funext_iff,incidence_flow,Pi.zero_apply]

variable [DecidableEq E]

def KVL (u : E → ℝ) :=
  ∀ x, ∀ p : D.underlying.Walk x x, p.IsCycle → u ⬝ᵥ D.signedWalk p = 0

def CurrentVector := {w : E → ℝ // D.KCL w}

def VoltageVector := {u : E → ℝ // D.KVL u}

structure ElectricNetwork where
  connected : D.underlying.Connected
  current : E → ℝ
  voltage : E → ℝ
  current_law : D.KCL current
  voltage_law : D.KVL voltage

variable [Fintype V]

theorem kvl_vector {u : E → ℝ} : D.KVL u ↔ D.CutVector u := D.zero_on_cycles.symm

theorem kvl_matrix (u : E → ℝ) : D.KVL u ↔ D.allCycles *ᵥ u = 0 := by
  rw [D.kvl_vector,← D.mem_cutSpace,D.cut_orthogonal]
  constructor
  · exact fun h => funext fun i => (dotProduct_comm i.val u).trans (h _ i.property)
  exact fun h g m => (dotProduct_comm u g).trans (congrFun h ⟨g,m⟩)

theorem tellegen (N N' : D.ElectricNetwork) :
    N.voltage ⬝ᵥ N'.current = 0 ∧ N.current ⬝ᵥ N'.voltage = 0 := by
  rw [dotProduct_comm N.current]
  exact ⟨D.orthogonal (D.mem_cutSpace.mpr (D.kvl_vector.mp N.voltage_law))
            (D.mem_cycleSpace.mpr (D.kcl_vector.mp N'.current_law)),
         D.orthogonal (D.mem_cutSpace.mpr (D.kvl_vector.mp N'.voltage_law))
            (D.mem_cycleSpace.mpr (D.kcl_vector.mp N.current_law))⟩

omit [DecidableEq E] in
theorem kcl_basis [Fintype I] {B : Matrix I E ℝ} (b : BasisMatrix B D.cutSpace) (w : E → ℝ) :
    D.KCL w ↔ B *ᵥ w = 0 := by
  rw [D.kcl_vector,← D.mem_cycleSpace,D.cycle_orthogonal,b.vanishes]

theorem kvl_basis [Fintype I] {C : Matrix I E ℝ} (c : BasisMatrix C D.cycleSpace) (u : E → ℝ) :
    D.KVL u ↔ C *ᵥ u = 0 := by
  rw [D.kvl_vector,← D.mem_cutSpace,D.cut_orthogonal,c.vanishes]
  simp only [dotProduct_comm u]

omit [DecidableEq E] in
theorem network_dimensions (connected : D.underlying.Connected) :
    D.realIncidence.rank = D.order - 1 ∧ Module.finrank ℝ D.cutSpace = D.order - 1 ∧
    Module.finrank ℝ D.cycleSpace = D.size + 1 - D.order := by
  have c := D.underlying.connected_iff_one.mp connected
  rw [D.component_count_underlying] at c
  rw [D.cut_dimension,D.cycle_dimension,c]
  have k := D.incidence_rank
  exact ⟨by omega,rfl,rfl⟩

variable {F : Finset E} (t : D.underlying.SpanningForest F)

theorem independent_currents :
    LinearIndependent ℝ (D.bondMatrix t).row ∧
    ∀ w, D.KCL w ↔ D.bondMatrix t *ᵥ w = 0 :=
  ⟨(D.bond_basis t).1,D.kcl_basis (D.bond_basis t)⟩

theorem independent_voltages :
    LinearIndependent ℝ (D.cycleMatrix t).row ∧
    ∀ u, D.KVL u ↔ D.cycleMatrix t *ᵥ u = 0 :=
  ⟨(D.cycle_basis t).1,D.kvl_basis (D.cycle_basis t)⟩

theorem recover_current (w : E → ℝ) :
    D.KCL w ↔ (D.cycleMatrix t)ᵀ *ᵥ (fun i => w i.val) = w := by
  rw [mulVec_transpose,D.kcl_vector]
  exact ⟨D.cycle_expansion t,fun e => D.mem_cycleSpace.mp
    (e ▸ (D.cycle_basis t).contains (fun i => w i.val))⟩

theorem recover_voltage (u : E → ℝ) :
    D.KVL u ↔ (D.bondMatrix t)ᵀ *ᵥ (fun i => u i.val) = u := by
  rw [mulVec_transpose,D.kvl_vector]
  exact ⟨D.bond_expansion t,fun e => D.mem_cutSpace.mp
    (e ▸ (D.bond_basis t).contains (fun i => u i.val))⟩

theorem tree_currents {w : E → ℝ} (m : D.KCL w) :
    (fun i : F => w i.val) =
      -(columnsOn (D.bondMatrix t) Fᶜ *ᵥ fun i => w i.val) := by
  have h := congrArg (fun f : E → ℝ => (fun i : F => f i.val)) ((D.recover_current t w).mp m)
  change (columnsOn (D.cycleMatrix t) F)ᵀ *ᵥ (fun i => w i.val) = _ at h
  rw [(D.opposite_blocks t).1,transpose_neg,transpose_transpose,neg_mulVec] at h
  exact h.symm

theorem cotree_voltages {u : E → ℝ} (m : D.KVL u) :
    (fun i : ↥(Fᶜ : Finset E) => u i.val) =
      -(columnsOn (D.cycleMatrix t) F *ᵥ fun i => u i.val) := by
  have h := congrArg (fun f : E → ℝ => (fun i : ↥(Fᶜ : Finset E) => f i.val))
    ((D.recover_voltage t u).mp m)
  change (columnsOn (D.bondMatrix t) Fᶜ)ᵀ *ᵥ (fun i => u i.val) = _ at h
  rw [(D.opposite_blocks t).2,transpose_neg,transpose_transpose,neg_mulVec] at h
  exact h.symm

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] in
theorem coordinate_solution [Fintype I] [DecidableEq I] {A : Matrix I E ℤ}
    {U : Submodule ℝ (E → ℝ)} {idx : I → E} (b : BasisMatrix (realRows A) U)
    (p : StandardColumns A idx) (f : E → ℝ) :
    f ∈ U ↔ (realRows A)ᵀ *ᵥ (fun i => f (idx i)) = f := by
  rw [mulVec_transpose]
  refine ⟨fun h => ?_,fun e => e ▸ b.contains (fun i => f (idx i))⟩
  rw [← b.2,Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c,t⟩ := h
  have eq : c ᵥ* realRows A = f := by rw [vecMul_eq_sum];exact t
  have r : (fun i => (c ᵥ* realRows A) (idx i)) = c := by
    funext i
    simp [vecMul,dotProduct,realRows,p]
  rw [← eq,r]

end Xu.DGraph
