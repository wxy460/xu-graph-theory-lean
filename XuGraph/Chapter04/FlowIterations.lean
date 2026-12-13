import XuGraph.Chapter04.AugmentationCount

namespace Xu.CapacityNetwork
open Finset
open scoped Classical
variable {V E : Type*} (N : CapacityNetwork V E)

inductive Iterates (P : (E → ℝ) → N.Route → Prop) :
    ℕ → (E → ℝ) → (E → ℝ) → Prop where
  | done (f) : Iterates P 0 f f
  | step {n f g p} (a : P f p) (rest : Iterates P n (N.augment f p) g) :
      Iterates P (n+1) f g

variable {f g : E → ℝ} {n : ℕ} {P R : (E → ℝ) → N.Route → Prop}

theorem iterates_weaken (h : N.Iterates P n f g) (w : ∀ f p, P f p → R f p) :
    N.Iterates R n f g := by
  induction h with
  | done => exact .done _
  | step i _ ih => exact .step (w _ _ i) ih

theorem iterates_append {m : ℕ} {u : E → ℝ} (h : N.Iterates P n f g) (k : N.Iterates P m g u) :
    N.Iterates P (n+m) f u := by
  induction h with
  | done => simpa using k
  | step i _ ih => rw [Nat.succ_add];exact .step i (ih k)

theorem shortest_iterations (h : N.Iterates N.Shortest n f g) :
    N.Iterates N.Augmenting n f g :=
  N.iterates_weaken h fun _ _ i => i.1

variable [Fintype E] [DecidableEq V]

theorem iterated_flow (h : N.Flow f) (r : N.Iterates N.Augmenting n f g) :
    N.Flow g ∧ N.value f ≤ N.value g := by
  induction r with
  | done => exact ⟨h,le_rfl⟩
  | step a _ ih =>
    obtain ⟨i,j⟩ := N.augmented h a
    obtain ⟨k,l⟩ := ih i
    exact ⟨k,(show _ ≤ _ from le_trans (le_add_of_nonneg_right (N.bottleneck_pos a).le) j.ge).trans l⟩

theorem integer_iterations (i : N.Integral) (h : N.IntegralFlow f)
    (r : N.Iterates N.Augmenting n f g) : N.IntegralFlow g ∧ N.value f + ↑n ≤ N.value g := by
  induction r with
  | done => exact ⟨h,by simp⟩
  | @step n f g p a _ ih =>
    obtain ⟨k,d⟩ := N.bottleneck_nat i h p
    have b := N.bottleneck_pos a
    rw [d] at b
    have l : (1 : ℝ) ≤ ↑k := by exact_mod_cast (show 1 ≤ k from Nat.cast_pos.mp b)
    obtain ⟨t,q⟩ := ih (N.integer_augment i h a)
    rw [(N.augmented h.1 a).2,d] at q
    exact ⟨t,by push_cast;linarith⟩

def sourceCut : N.Cut := ⟨{N.source},rfl,N.distinct.symm⟩

variable [Fintype V]

theorem integer_bound (i : N.Integral) (h : N.IntegralFlow f) (r : N.Iterates N.Augmenting n f g) :
    N.value f + ↑n ≤ N.capacity N.sourceCut := by
  obtain ⟨t,q⟩ := N.integer_iterations i h r
  exact q.trans (N.weak_duality _ t.1 _)

theorem zero_bound (i : N.Integral) (r : N.Iterates N.Augmenting n 0 g) :
    (n : ℝ) ≤ N.capacity N.sourceCut := by
  have h := N.integer_bound i ⟨N.zero_flow,fun _ => ⟨0,(Nat.cast_zero).symm⟩⟩ r
  simpa [value,net] using h

omit [DecidableEq V] in
theorem shortest_count (r : N.Iterates N.Shortest n f g) :
    (N.remainingPairs g).card + n ≤ (N.remainingPairs f).card := by
  induction r with
  | done => simp
  | step a _ ih =>
    have d := N.remaining_decreases a
    omega

omit [DecidableEq V] in
theorem edmonds_karp_bound (r : N.Iterates N.Shortest n f g) :
    n ≤ Fintype.card E * (Fintype.card V / 2) ∧ 2*n ≤ Fintype.card V * Fintype.card E := by
  have a := (N.shortest_count r).trans (N.remaining_bound f)
  have l := Nat.mul_le_mul_left (Fintype.card E) (show 2*(Fintype.card V/2) ≤ Fintype.card V by omega)
  rw [← mul_assoc,mul_comm (Fintype.card E) 2,mul_assoc,mul_comm (Fintype.card E) (Fintype.card V)] at l
  omega

theorem finish (h : N.Flow f) (k : ¬N.Augmentable f) :
    N.Maximum f ∧ N.Minimum (N.reachableCut f k) ∧ N.value f = N.capacity (N.reachableCut f k) := by
  have i := N.tight_cut h k
  have m := N.optimal_of_equal f h _ i
  exact ⟨m.1,m.2,i⟩

theorem edmonds_karp (h : N.Flow f) :
    ∃ n g C, N.Iterates N.Shortest n f g ∧ 2*n ≤ Fintype.card V * Fintype.card E ∧
      N.Maximum g ∧ N.Minimum C ∧ N.value g = N.capacity C := by
  suffices ∀ b, (N.remainingPairs f).card ≤ b →
      ∃ n g, N.Iterates N.Shortest n f g ∧ ¬N.Augmentable g by
    obtain ⟨n,g,r,a⟩ := this _ le_rfl
    have t := (N.iterated_flow h (N.shortest_iterations r)).1
    exact ⟨n,g,_,r,(N.edmonds_karp_bound r).2,N.finish t a⟩
  clear h
  intro b
  induction b generalizing f with
  | zero =>
    intro q
    refine ⟨0,f,.done _,fun i => ?_⟩
    obtain ⟨p,a,_⟩ := N.exists_shortest i
    have l := N.remaining_decreases a
    omega
  | succ b ih =>
    intro q
    by_cases i : N.Augmentable f
    · obtain ⟨p,a,_⟩ := N.exists_shortest i
      have l := N.remaining_decreases a
      obtain ⟨n,g,r,t⟩ := ih (f := N.augment f p) (by omega)
      exact ⟨_,_,.step a r,t⟩
    exact ⟨_,_,.done _,i⟩

end Xu.CapacityNetwork
