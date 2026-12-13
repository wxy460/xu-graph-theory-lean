import XuGraph.Chapter04.RotatingTransport

namespace Xu.Endless
open Filter
open scoped Topology
noncomputable section

def route : ℕ → graph.paired.DirectedWalk 0 7
  | 0 => seed
  | j+1 => legs j

def flow : ℕ → E → ℝ
  | 0 => 0
  | n+1 => N.augment (flow n) (route n)

def A (n : ℕ) : E := if n%3 = 0 then 0 else if n%3 = 1 then 2 else 1

theorem cycle (n : ℕ) : Fits (legs n) (A n) (A (n+2)) (A (n+1)) := by
  rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h|h|h
  · simpa [legs,A,h,show (n+1)%3 = 1 by omega,show (n+2)%3 = 2 by omega] using schedules.1
  · simpa [legs,A,h,show (n+1)%3 = 2 by omega,show (n+2)%3 = 0 by omega] using schedules.2.1
  simpa [legs,A,h,show (n+1)%3 = 0 by omega,show (n+2)%3 = 1 by omega] using schedules.2.2

theorem pattern (n : ℕ) :
    Stage (flow (n+1)) (ratio^n) (A n) (A (n+2)) (A (n+1)) := by
  induction n with
  | zero => rw [pow_zero];exact at_seed
  | succ n ih =>
    have t := ih.rotate (cycle n) (pow_pos pos _) (pow_le_one₀ pos.le small.le)
    have r : A (n+1+2) = A n := by
      unfold A
      rw [show (n+1+2)%3 = n%3 by omega]
    rw [r,pow_succ]
    exact t

theorem admissible (n : ℕ) :
    N.Augmenting (flow n) (route n) ∧ N.bottleneck (flow n) (route n) = ratio^n := by
  cases n with
  | zero => rw [pow_zero];exact seed_step
  | succ j =>
    rw [pow_succ]
    exact (pattern j).gain (cycle j) (pow_pos pos _) (pow_le_one₀ pos.le small.le)

theorem sequence (n : ℕ) :
    N.Iterates N.Augmenting n 0 (flow n) ∧ N.Flow (flow n) ∧
    N.value (flow (n+1)) = N.value (flow n) + ratio^n := by
  have t : N.Iterates N.Augmenting n 0 (flow n) := by
    induction n with
    | zero => exact .done _
    | succ j ih =>
      exact N.iterates_append ih (.step (p := route j) (admissible j).1 (.done _))
  have w := (N.iterated_flow N.zero_flow t).1
  refine ⟨t,w,?_⟩
  rw [flow,(N.augmented w (admissible n).1).2,(admissible n).2]

theorem limit :
    Tendsto (fun n => N.value (flow n)) atTop (𝓝 (2 + ratio)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small).const_mul (1 + ratio)
  have eq : (fun n => N.value (flow (n+1))) = fun n => 2 + ratio - (1 + ratio)*ratio^n :=
    funext fun n => eq_sub_of_add_eq (pattern n).total
  rw [eq]
  simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x := 2 + ratio)).sub t

theorem fails :
    Irrational (N.weight 1) ∧ (∀ n, N.Flow (flow n) ∧ N.Augmenting (flow n) (route n) ∧
        flow (n+1) = N.augment (flow n) (route n) ∧ N.value (flow n) < N.value (flow (n+1))) ∧
    ∃ g, N.Maximum g ∧ 10 ≤ N.value g ∧
      ¬Tendsto (fun n => N.value (flow n)) atTop (𝓝 (N.value g)) := by
  refine ⟨irrational,fun n => ⟨(sequence n).2.1,(admissible n).1,rfl,
    by rw [(sequence n).2.2];exact lt_add_of_pos_right _ (pow_pos pos n)⟩,?_⟩
  obtain ⟨g,h⟩ := N.maximum_exists
  obtain ⟨f,w,k⟩ := large
  have j := k.ge.trans (h.2 _ w)
  exact ⟨g,h,j,fun t => by linarith [tendsto_nhds_unique limit t,small]⟩

end
end Xu.Endless
