import XuGraph.Chapter02.CutCycleSpaces
import XuGraph.Chapter01.BalancedOrientation
import XuGraph.Chapter01.CycleSets

namespace Xu.DGraph
open Matrix Finset
variable {V E : Type*} (D : DGraph V E) [DecidableEq E]

def reverseEdges (B : Finset E) : DGraph V E :=
  ⟨D.vertices,fun e => if e ∈ B then (D.ends e).swap else D.ends e⟩

noncomputable def reverseWeight (B : Finset E) (f : E → ℝ) : E → ℝ :=
  fun e => if e ∈ B then -f e else f e

theorem reverse_twice (B : Finset E) : (D.reverseEdges B).reverseEdges B = D := by
  apply DGraph.ext
  funext e
  by_cases a : e ∈ B <;> simp [reverseEdges,a]

variable [Fintype E]

theorem reorientation (H : DGraph V E) (same : H.underlying = D.underlying) :
    ∃ B, D.reverseEdges B = H := by
  classical
  let B := univ.filter fun e => D.ends e ≠ H.ends e
  refine ⟨B,DGraph.ext ?_⟩
  funext e
  have pair : s(H.tail e,H.head e) = s(D.tail e,D.head e) :=
    congrArg (fun G => G.ends e) same
  change (if e ∈ B then (D.ends e).swap else D.ends e) = H.ends e
  simp only [B,mem_filter,mem_univ,true_and]
  split
  next n =>
    rcases Sym2.eq_iff.mp pair with h|h
    · exact (n (Prod.ext h.1.symm h.2.symm)).elim
    exact Prod.ext h.1.symm h.2.symm
  next n => exact not_not.mp n

variable [DecidableEq V]

theorem reverse_edges_cycle (B : Finset E) {f : E → ℝ} (h : D.CycleVector f) :
    (D.reverseEdges B).CycleVector (reverseWeight B f) := by
  rw [← D.mem_cycleSpace,cycleSpace,LinearMap.mem_ker,mulVecLin_apply] at h
  rw [← mem_cycleSpace,cycleSpace,LinearMap.mem_ker,mulVecLin_apply,← h]
  funext x
  apply sum_congr rfl
  intro e _
  by_cases m : e ∈ B
  · simp [realIncidence,incidence,reverseWeight,reverseEdges,tail,head,m]
    ring
  simp [realIncidence,incidence,reverseWeight,reverseEdges,tail,head,m]

omit [DecidableEq E] in
theorem integral_balance (f : E → ℤ) :
    D.CycleVector (fun e => (f e : ℝ)) ↔ ∀ v, ∑ e, D.incidence v e * f e = 0 := by
  rw [← D.mem_cycleSpace,cycleSpace,LinearMap.mem_ker,mulVecLin_apply,funext_iff]
  refine forall_congr' fun v => ?_
  rw [← Int.cast_eq_zero (α := ℝ)]
  simp [mulVec,dotProduct,realIncidence]

omit [DecidableEq E] in
theorem odd_support_even (f : E → ℤ) (h : D.CycleVector fun e => (f e : ℝ)) :
    D.underlying.EvenOn (univ.filter fun e => Odd (f e)) := by
  intro v
  let d (e : E) := if Odd (f e) then UGraph.multiplicity v (D.underlying.ends e) else 0
  have each (e : E) : Even ((d e : ℤ) - D.incidence v e * f e) := by
    rw [Int.even_iff]
    by_cases a : D.tail e = v <;> by_cases b : D.head e = v <;>
      simp [d,UGraph.multiplicity,underlying,incidence,a,b,Int.odd_iff] <;> split <;> omega
  have ev := sum_induction (s := univ) (fun e => (d e : ℤ) - D.incidence v e * f e)
    Even (fun _ _ a b => a.add b) ⟨0,by simp⟩ (fun e _ => each e)
  rw [sum_sub_distrib,(D.integral_balance f).mp h v,sub_zero,← Nat.cast_sum,Int.even_coe_nat] at ev
  rw [UGraph.degreeOn,sum_filter]
  exact ev

omit [DecidableEq E] in
theorem all_ones (b : D.Balanced) : D.CycleVector (fun _ => (1 : ℝ)) := by
  have h := D.integral_balance (fun _ => 1)
  simp only [Int.cast_one] at h
  apply h.mpr
  intro v
  have a := congrArg (Nat.cast : ℕ → ℤ) (show D.outDegree v = D.inDegree v from b v)
  simpa [incidence,sum_sub_distrib,sub_eq_zero,outDegree,inDegree] using a

omit [DecidableEq E] in
theorem unit_iff_even [Fintype V] :
    (∃ f : E → ℤ, D.CycleVector (fun e => (f e : ℝ)) ∧ ∀ e, f e = -1 ∨ f e = 1) ↔
      D.underlying.EvenGraph := by
  classical
  constructor
  · rintro ⟨f,c,a⟩
    have h := D.odd_support_even f c
    have eq : univ.filter (fun e => Odd (f e)) = univ := by
      apply eq_univ_of_forall
      intro e
      apply mem_filter.mpr
      refine ⟨mem_univ e,?_⟩
      rcases a e with j|j <;> rw [j,Int.odd_iff] <;> decide
    rw [eq] at h
    exact h
  intro even
  obtain ⟨H,o,b⟩ := D.underlying.even_iff_balanced_orientation.mp even
  obtain ⟨B,rfl⟩ := D.reorientation H o
  have z := (D.reverseEdges B).reverse_edges_cycle B ((D.reverseEdges B).all_ones b)
  rw [D.reverse_twice] at z
  refine ⟨fun e => if e ∈ B then -1 else 1,?_,fun e => by by_cases k : e ∈ B <;> simp [k]⟩
  simpa [reverseWeight,apply_ite] using z

end Xu.DGraph
