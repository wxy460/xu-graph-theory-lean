import XuGraph.Chapter04.FastTransport
namespace Xu.Figure418
open FlowTable Marking

theorem fifo {m : ℕ} (h : 0 < m) :
    (T m).run 0 = ⟨⟨full m,Q m 2⟩,[⟨0,Q m 0⟩,⟨top m,Q m 1⟩]⟩ := by
  obtain ⟨s,_,t,_,b,_⟩ := rounds h
  obtain ⟨v,w⟩ := changed h
  have f : 7 ∉ (Q m 2).entries := by rw [b];decide
  change Marking.run (T m).graph 0 7 (T m).adj (T m).limit (38+1+1+1) 0 = _
  rw [Marking.run]
  change (if 7 ∈ (Q m 0).entries then addPass
    (Marking.run (T m).graph 0 7 (T m).adj (T m).limit (38+1+1)
      (change (T m).limit 0 ((Q m 0).trace 7).reverse).1) ⟨0,Q m 0⟩ else _) = _
  rw [if_pos s,v,Marking.run]
  change addPass (if 7 ∈ (Q m 1).entries then addPass
    (Marking.run (T m).graph 0 7 (T m).adj (T m).limit (38+1)
      (change (T m).limit (top m) ((Q m 1).trace 7).reverse).1)
        ⟨top m,Q m 1⟩ else _) _ = _
  rw [if_pos t,w,Marking.run]
  change addPass (addPass (if 7 ∈ (Q m 2).entries then _ else
    (⟨⟨full m,Q m 2⟩,[]⟩ : Result (Fin 8) (Fin 10) ℕ)) _) _ = _
  rw [if_neg f]
  rfl

theorem two_passes {m : ℕ} (h : 0 < m) :
    ((T m).run 0).history.length = 2 ∧ ((T m).run 0).last.flow = full m ∧
    (N m).Iterates (N m).Shortest 2 0 (lift (full m)) ∧ (N m).Maximum (lift (full m)) := by
  have z : (T m).Valid 0 := by
    refine ⟨fun _ => Nat.zero_le _,fun _ _ _ => ?_⟩
    simp [sent,received]
  have i := ((T m).correct z).1
  rw [fifo h] at i ⊢
  have v : (Nat.cast : ℕ → ℝ) ∘ (0 : Fin 10 → ℕ) = 0 := by funext e;simp
  rw [v] at i
  exact ⟨rfl,rfl,i,(max_value m).1⟩

def position (k : ℕ) : Fin 10 → ℕ :=
  if k%2 = 0 then full (k/2) else odd (k/2)

theorem after {m k : ℕ} (h : k ≤ 2*m) :
    (N m).Iterates (N m).Augmenting k 0 (lift (position k)) ∧
      (N m).value (lift (position k)) = k := by
  by_cases w : k%2 = 0
  · rw [position,if_pos w]
    obtain ⟨it,_,v⟩ := alternating (show k/2 ≤ m by omega)
    have r : 2*(k/2) = k := by omega
    rw [r] at it
    exact ⟨it,v.trans (by exact_mod_cast r)⟩
  rw [position,if_neg w]
  have r : 2*(k/2) + 1 = k := by omega
  obtain ⟨it,u,v⟩ := alternating (show k/2 ≤ m by omega)
  obtain ⟨a,b,c⟩ := forward_step (show k/2 < m by omega) u
  have t := (N m).iterates_append it (show (N m).Iterates (N m).Augmenting 1
      (lift (full (k/2))) ((N m).augment (lift (full (k/2))) (down m)) from
        .step (p := down m) a (.done _))
  have q := ((N m).augmented u a).2
  rw [b,r] at t
  rw [b,c,v] at q
  exact ⟨t,q.trans (by exact_mod_cast r)⟩

theorem both_counts {m : ℕ} (h : 0 < m) :
    ((T m).run 0).history.length + 1 = 3 ∧
    (∀ k ≤ 2*m, (N m).value (lift (position k)) = k) ∧
    (∀ k < 2*m, ¬ (N m).Maximum (lift (position k))) ∧
    (N m).Maximum (lift (position (2*m))) := by
  refine ⟨by rw [(two_passes h).1],fun _ t => (after t).2,fun k t z => ?_,?_⟩
  · have b := z.2 _ (max_value m).1.1
    rw [(max_value m).2,(after t.le).2] at b
    exact t.not_ge (by exact_mod_cast b)
  rw [position,if_pos (by omega),show 2*m/2 = m by omega]
  exact (max_value m).1

end Xu.Figure418
