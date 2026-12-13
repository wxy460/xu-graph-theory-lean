import XuGraph.Chapter05.HungarianCover

namespace Xu.Hungarian
open Finset

variable {X Y E : Type*} {L : E → X} {R : E → Y} {A : List E} {xs : List X}
  {M : Finset E} {r : Report X Y E} {q : Outcome X Y E} {U : Finset X}
  {many : Bool} {D : Frame X Y E}

def probes (A : List E) (p : E → Bool) : ℕ :=
  min A.length ((A.takeWhile fun e => !p e).length + 1)

section
variable [DecidableEq X] [DecidableEq Y] [DecidableEq E]
  (L : E → X) (R : E → Y) (A : List E) (M : Finset E)

def scans (st : Finset X × Finset Y) :=
  let p := fun e => decide (L e ∈ st.1 ∧ R e ∉ st.2)
  probes A p + (match A.find? p with
    | some e => probes A (fun f => decide (f ∈ M ∧ R f = R e))
    | none => 0) + 1

def cost (n : ℕ) (q : Outcome X Y E) :=
  n + M.card + 1 + ((q.past ++ [(q.state.S,q.state.T)]).map (scans L R A M)).sum +
    (q.path.getD []).length

def work (n : ℕ) (r : Report X Y E) :=
  (r.log.map (fun z => cost L R A z.1 n z.2)).sum

end

theorem sum_scans [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    (L : E → X) (R : E → Y) (A : List E) (M : Finset E) (l : List (Finset X × Finset Y)) :
    (l.map (scans L R A M)).sum ≤ l.length * (2*A.length+1) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have h : scans L R A M s ≤ 2*A.length+1 := by
      unfold scans probes
      dsimp only
      rw [two_mul]
      apply Nat.add_le_add_right
      apply Nat.add_le_add (min_le_left _ _)
      split
      · exact min_le_left _ _
      exact Nat.zero_le _
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul]
    omega

theorem subset_bound [DecidableEq E] (t : ∀ e ∈ M, e ∈ A) : M.card ≤ A.length :=
  (card_le_card (show M ⊆ A.toFinset from fun _ i => List.mem_toFinset.mpr (t _ i))).trans
    A.toFinset_card_le

variable [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Nonempty Y]

theorem Trace.path_length (s : Trace L R A M D q) (v : Valid L R A M U D) :
    (q.path.getD []).length ≤ A.length := by
  cases p : q.path with
  | none => simp
  | some P =>
    obtain ⟨_,_,_,w,g,rfl,t⟩ := s.augment v p
    have u : w.edges.toFinset.card ≤ A.length :=
      subset_bound fun e i => t e (List.mem_toFinset.mp i)
    rw [List.toFinset_card_of_nodup g.1.1.1] at u
    exact u

theorem Trace.cost_bound (s : Trace L R A M D q) (v : Valid L R A M U D) (n : ℕ) :
    cost L R A M n q ≤ n + 3*(A.length+1)^2 := by
  have i := s.path_length v
  have b := subset_bound v.used
  have k := sum_scans L R A M (q.past ++ [(q.state.S,q.state.T)])
  rw [List.length_append,List.length_singleton] at k
  have d := (s.valid v).small
  rw [s.depth] at d
  have t := k.trans (Nat.mul_le_mul_right (2*A.length+1)
    (show q.past.length+1 ≤ A.length+1 by omega))
  unfold cost
  nlinarith

variable [Finite E]

theorem Execution.bound_work (t : Execution L R A xs many M r) (m : (Ports.graph L R).FreeEdges M)
    (a : ∀ e ∈ M, e ∈ A) :
    work L R A xs.length r ≤ (r.rounds.length+1)*(xs.length + 3*(A.length+1)^2) := by
  induction t with
  | stop s p =>
    simpa [work,Report.log] using s.cost_bound (begin_round _ _ m a) xs.length
  | more s p _ ih =>
    have v := begin_round xs many m a
    obtain ⟨g,_,j⟩ := s.increase v p
    specialize ih g j
    have z := s.cost_bound v xs.length
    simp only [work,Report.log,Report.before,List.cons_append,List.map_cons,
      List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.succ_mul]
    omega

theorem complexity (many : Bool) (m : (Ports.graph L R).FreeEdges M)
    (x : ∀ x, x ∈ xs) (a : ∀ e ∈ M, e ∈ A) (n : 0 < xs.length) (k : 0 < A.length) :
    work L R A xs.length (run L R A xs many M) ≤ 26 * xs.length * A.length^2 := by
  have t := run_correct many m a x
  obtain ⟨v,_,_,c⟩ := t.finish m a
  have g := bound v.free x
  have l := subset_bound v.used
  apply (t.bound_work m a).trans
  rw [mul_add]
  have u : (run L R A xs many M).rounds.length + 1 ≤ 2 * xs.length := by omega
  have w : (run L R A xs many M).rounds.length + 1 ≤ 2 * A.length^2 := by
    nlinarith [Nat.pow_le_pow_right k (show 1 ≤ 2 by decide)]
  have y := Nat.mul_le_mul w (le_refl xs.length)
  have z := Nat.mul_le_mul u (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
    (show A.length+1 ≤ 2*A.length by omega) 2))
  exact (add_le_add y z).trans_eq (by ring)

end Xu.Hungarian
