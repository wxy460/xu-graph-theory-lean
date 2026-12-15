import XuGraph.Chapter06.ThreeSample

namespace Xu
open Finset
noncomputable section
namespace ThreeSample

set_option maxHeartbeats 1000000 in
theorem initial : ∀ k : Bool, ∀ r ∈ rows k, ∀ v, (graph k).netFlux (before r) v = excess k r v := by
  simp only [DGraph.netFlux_sums]
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem adjusted : ∀ k : Bool, ∀ r ∈ rows k, zero k r → ∀ v, (graph k).netFlux (after r) v = 0 := by
  simp only [DGraph.netFlux_sums]
  decide +kernel

theorem individual : ∀ k : Bool, ∀ r ∈ rows k, ∀ e : Edge k,
    |after r e| < 3 ∧ after r e ≠ 0 ∧ before r e ≡ after r e [ZMOD 3] := by
  decide +kernel

theorem modular {k : Bool} {r : Row} (h : r ∈ rows k) :
    (graph k).NZMod 3 (before r) ↔ zero k r := by
  have e : (graph k).ModFlow 3 (before r) ↔ zero k r := by
    simp only [DGraph.ModFlow,zero,level,initial k r h,Int.dvd_iff_emod_eq_zero,Nat.cast_ofNat]
  refine ⟨fun g => e.mp g.1,fun u => ⟨e.mpr u,fun i => ?_⟩⟩
  simp only [before,unit]
  split <;> decide

theorem integral {k : Bool} {r : Row} (h : r ∈ rows k) (v : zero k r) :
    (graph k).NZFlow 3 (after r) ∧ Congruent 3 (before r) (after (k := k) r) := by
  refine ⟨⟨⟨DGraph.integer_iff.mpr (adjusted k r h v),fun e => ?_⟩,
    fun e => (individual k r h e).2.1⟩,fun e => (individual k r h e).2.2⟩
  exact (individual k r h e).1

theorem row_iff (k : Bool) (r : Row) :
    r ∈ rows k ↔ ∀ i, r.val i ≤ size k i := by
  cases r with
  | mk a b c =>
    simp only [rows,List.mem_flatMap,List.mem_range,List.mem_map,Row.mk.injEq,Fin.forall_fin_succ]
    simp [Row.val]

def flows (k : Bool) := (rows k).filter fun r => decide (zero k r)

theorem table (k : Bool) (r : Row) :
    r ∈ flows k ↔ (∀ i, r.val i ≤ size k i) ∧ (graph k).NZMod 3 (before r) := by
  simp only [flows,List.mem_filter,decide_eq_true_eq,← row_iff]
  exact and_congr_right fun m => (modular m).symm

theorem number : (flows true).length = 8 ∧ (flows false).length = 6 := by decide +kernel

end ThreeSample

end
end Xu
