import XuGraph.Chapter04.SlowTransport

namespace Xu.Figure418
open FlowTable Marking
set_option maxHeartbeats 1000000

def phase (m : ℕ) (j : Fin 3) : Fin 10 → ℕ :=
  if j = 0 then 0 else if j = 1 then top m else full m

def Q (m : ℕ) (j : Fin 3) := Marking.labels (T m).graph 0 7 (T m).adj
  (T m).limit (phase m j)

theorem invariant {m : ℕ} (h : 0 < m) (j : Fin 3) : Q m j = Q 1 j := by
  have b : Marking.positive (T m).limit (phase m j) = Marking.positive (T 1).limit (phase 1 j) := by
    funext ⟨e,t⟩
    fin_cases j <;> cases t <;> simp +decide [positive,Marking.slack,T,phase,top,full]
    all_goals split_ifs <;> simp [h] <;> omega
  unfold Q Marking.labels
  rw [b]
  rfl

theorem rounds {m : ℕ} (h : 0 < m) :
    7 ∈ (Q m 0).entries ∧ ((Q m 0).trace 7).reverse = [(0,false),(1,false),(2,false),(3,false)] ∧
    7 ∈ (Q m 1).entries ∧ ((Q m 1).trace 7).reverse = [(4,false),(5,false),(6,false),(7,false)] ∧
    (Q m 2).entries = [0] ∧ (Q m 2).pending = [] := by
  rw [invariant h,invariant h,invariant h]
  decide +kernel

theorem changed {m : ℕ} (h : 0 < m) :
    (change (T m).limit 0 ((Q m 0).trace 7).reverse).1 = top m ∧
    (change (T m).limit (top m) ((Q m 1).trace 7).reverse).1 = full m := by
  obtain ⟨_,a,_,b,_⟩ := rounds h
  rw [a,b]
  have u : amount (T m).limit 0 [(0,false),(1,false),(2,false),(3,false)] = m := by
    change min (min (min m m) m) m = m
    simp
  have l : amount (T m).limit (top m) [(4,false),(5,false),(6,false),(7,false)] = m := by
    change min (min (min m m) m) m = m
    simp
  have up : ∀ e : Fin 10,
      ((e,false) ∈ [(0,false),(1,false),(2,false),(3,false)] ↔ e < 4) ∧
      (e,true) ∉ [(0,false),(1,false),(2,false),(3,false)] := by decide +kernel
  have lo : ∀ e : Fin 10,
      ((e,false) ∈ [(4,false),(5,false),(6,false),(7,false)] ↔ ¬ e < 4 ∧ e < 8) ∧
      (e,true) ∉ [(4,false),(5,false),(6,false),(7,false)] := by decide +kernel
  unfold change
  rw [u,l]
  constructor <;> funext e
  · simp only [adjust,(up e).1,(up e).2,if_false,Pi.zero_apply,zero_add,tsub_zero,top]
  simp only [adjust,(lo e).1,(lo e).2,if_false,tsub_zero,top,full]
  split_ifs <;> omega

end Xu.Figure418
