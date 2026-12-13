import XuGraph.Chapter04.EndlessAugments

namespace Xu.Endless
open FlowTable Filter
open scoped Topology

def table : FlowTable 6 17 where
  ends := graph.ends
  limit := fun e => if e < 3 then 1 else if e = 16 then 10 else 6
  connected := N.connected

def optimum : E → ℕ := fun i => #v[0,0,0,6,6,6,0,0,0,0,0,0,6,6,6,0,10][i]

theorem sharp : N.Maximum (lift optimum) ∧ N.value (lift optimum) = 28 := by
  have b := table.solution (S := {0}) (k := 28) (f := optimum) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  have v (i : E) (t : i ≠ 1) : table.network.weight i = N.weight i := by
    change (if i < 3 then (1 : ℕ) else if i = 16 then 10 else 6 : ℕ) = (cap i : ℝ)
    unfold cap
    rw [if_neg t]
    split_ifs <;> norm_num
  refine ⟨⟨⟨fun i => ⟨(b.1.1.1 i).1,?_⟩,b.1.1.2⟩,fun f h => ?_⟩,?_⟩
  · by_cases t : i = 1
    · subst i; change ((0 : ℕ) : ℝ) ≤ ratio; simpa using pos.le
    rw [← v i t]
    exact (b.1.1.1 i).2
  · refine b.1.2 f ⟨fun i => ⟨(h.1 i).1,le_trans (h.1 i).2 ?_⟩,h.2⟩
    by_cases t : i = 1
    · subst i; change ratio ≤ ((1 : ℕ) : ℝ);simpa using small.le
    exact (v i t).ge
  simpa only [Nat.cast_ofNat] using b.2.2.1

theorem comparison :
    Tendsto (fun n => N.value (flow n)) atTop (𝓝 (2 + ratio)) ∧
    2 + ratio < 3 ∧ N.value (lift optimum) = 28 ∧ N.Maximum (lift optimum) :=
  ⟨limit,by linarith [small],sharp.2,sharp.1⟩

end Xu.Endless
