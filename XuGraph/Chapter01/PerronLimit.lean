import XuGraph.Chapter01.PerronPositive

namespace Xu.Perron
open Matrix Finset
noncomputable section

variable {V : Type*} [Fintype V] (A : Matrix V V ℝ)

def perturb (ε : ℝ) : Matrix V V ℝ := Matrix.of fun i j => A i j + ε

theorem increase {ε : ℝ} (pos : 0 ≤ ε) : feasible A ⊆ feasible (perturb A ε) := by
  rintro p ⟨r,x,le⟩
  refine ⟨r,x,fun i => (le i).trans ?_⟩
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pos) (x.1 j)

theorem perturb_bound {ε : ℝ} (le : ε ≤ 1) : bound (perturb A ε) ≤ bound (perturb A 1) :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => add_le_add_right le _

def candidates (t : ℝ) : Set (ℝ × ℝ × (V → ℝ)) :=
  (Set.Icc 0 1 ×ˢ Set.Icc t (bound (perturb A 1)) ×ˢ stdSimplex ℝ V) ∩
    {z | ∀ i, (perturb A z.1 *ᵥ z.2.2) i = z.2.1 * z.2.2 i}

theorem candidates_compact (t : ℝ) : IsCompact (candidates A t) := by
  unfold candidates
  apply (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_stdSimplex ℝ V))).inter_right
  rw [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact continuous_finset_sum _ fun j _ =>
      (continuous_const.add continuous_fst).mul
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  exact (continuous_fst.comp continuous_snd).mul
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

variable [Nonempty V]

theorem candidate_exists (nn : ∀ i j, 0 ≤ A i j) {p : ℝ × (V → ℝ)} (hp : p ∈ feasible A)
    {ε : ℝ} (he : ε ∈ Set.Ioc 0 1) : ε ∈ Prod.fst '' candidates A p.1 := by
  have pos (i j) : 0 < perturb A ε i j := add_pos_of_nonneg_of_pos (nn i j) he.1
  obtain ⟨q,hq,m,eig⟩ := positive_eigenpair _ pos
  have low := m _ (increase A he.1.le hp)
  have high := (feasible_bound _ (fun i j => (pos i j).le) hq).trans (perturb_bound A he.2)
  exact ⟨(ε,q),⟨⟨⟨he.1.le,he.2⟩,⟨low,high⟩,hq.2.1⟩,fun i => congrFun eig i⟩,rfl⟩

theorem nonnegative_eigenpair (nn : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (x : V → ℝ), 0 ≤ r ∧ x ∈ stdSimplex ℝ V ∧ A *ᵥ x = r • x ∧
      ∀ q ∈ feasible A, q.1 ≤ r := by
  obtain ⟨p,h,m⟩ := maximum A nn
  have contain : Set.Ioc (0:ℝ) 1 ⊆ Prod.fst '' candidates A p.1 :=
    fun _ he => candidate_exists A nn h he
  have closed := ((candidates_compact A p.1).image continuous_fst).isClosed
  have le := closure_minimal contain closed
  rw [closure_Ioc zero_ne_one] at le
  obtain ⟨⟨ε,r,x⟩,⟨⟨_,⟨low,_⟩,mem⟩,eig⟩,eq⟩ := le (Set.left_mem_Icc.mpr zero_le_one)
  change ε = 0 at eq
  subst ε
  refine ⟨r,x,h.1.trans low,mem,?_,fun q k => (m q k).trans low⟩
  have z : perturb A 0 = A := by ext;simp [perturb]
  funext i
  exact (congrArg (fun M => (M *ᵥ x) i) z.symm).trans (eig i)

end
end Xu.Perron
