import XuGraph.Chapter01.Layers
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Xu
open Finset
variable {V E : Type*} {k d : ℕ}

def directedMoore (d k : ℕ) := ∑ i ∈ range (k+1), d^i

def undirectedMoore (d k : ℕ) := 1 + d * ∑ i ∈ range k, (d-1)^i

theorem directedMoore_one (k : ℕ) : directedMoore 1 k = k+1 := by simp [directedMoore]

theorem directedMoore_geometric (d k : ℕ) (hd : 1 ≤ d) :
    directedMoore d k * (d-1) + 1 = d^(k+1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa [directedMoore] using geom_sum_mul_add b (k+1)

theorem undirectedMoore_two (k : ℕ) : undirectedMoore 2 k = 2*k+1 := by
  simp [undirectedMoore,Nat.add_comm]

theorem undirectedMoore_geometric (d k : ℕ) (hd : 2 ≤ d) :
    undirectedMoore d k * (d-2) + 2 = d * (d-1)^k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have sum := geom_sum_mul_add b k
  unfold undirectedMoore
  rw [show b+2-2 = b by omega,show b+2-1=b+1 by omega,← sum]
  ring

variable [Fintype V] [Fintype E] [DecidableEq V]
namespace DGraph
variable (D : DGraph V E)

def DegreeDiameter (d k : ℕ) := D.maxDegree = d ∧ D.diameter ≤ k

def Moore (d k : ℕ) := D.DegreeDiameter d k ∧ D.order = directedMoore d k

theorem moore_bound (h : D.diameter ≤ k) :
    D.order ≤ directedMoore D.maxDegree k := by
  obtain ⟨v⟩ := D.vertices
  exact (Chain.layer_cover v h).trans (sum_le_sum fun i _ => Chain.layer_pow v i D.incoming_bound)

theorem diameter_degree_one (strong : D.Strong) (hd : D.maxDegree = 1) :
    D.diameter = ↑(D.order - 1) := by
  have finite := D.diameter_finite.mpr strong
  obtain ⟨k,eq⟩ := ENat.ne_top_iff_exists.mp finite
  have upper : D.diameter ≤ ↑(D.order - 1) := Chain.diameter_bound (Chain.diameter_finite.mp finite)
  rw [← eq,ENat.coe_le_coe] at upper
  have low := D.moore_bound eq.ge
  rw [hd,directedMoore_one] at low
  rw [← eq]
  exact congrArg Nat.cast (show k = D.order - 1 by omega)

theorem diameter_lower (h : D.diameter ≤ k) (hd : 2 ≤ D.maxDegree) :
    Nat.clog D.maxDegree (D.order * (D.maxDegree-1) + 1) - 1 ≤ k := by
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right (D.maxDegree-1) (D.moore_bound h)) 1
  rw [directedMoore_geometric _ _ (by omega)] at le
  have := (Nat.clog_le_iff_le_pow hd).mpr le
  omega

end DGraph
namespace UGraph
variable (G : UGraph V E)

def DegreeDiameter (d k : ℕ) := G.maxDegree = d ∧ G.diameter ≤ k

def Moore (d k : ℕ) := G.DegreeDiameter d k ∧ G.order = undirectedMoore d k

theorem moore_bound (h : G.diameter ≤ k) :
    G.order ≤ undirectedMoore G.maxDegree k := by
  obtain ⟨v⟩ := G.vertices
  have le := Chain.layer_cover v h
  rw [sum_range_succ',Chain.layer_zero,add_comm] at le
  unfold undirectedMoore
  rw [mul_sum]
  exact le.trans (Nat.add_le_add_left (sum_le_sum fun i _ =>
    Chain.layer_nonreturn v i G.incoming_bound (fun _ _ _ a => a.trans (Sym2.eq_swap ..))) _)

theorem diameter_degree_two (h : G.diameter ≤ k) (hd : G.maxDegree = 2) :
    G.order / 2 ≤ k := by
  have low := G.moore_bound h
  rw [hd,undirectedMoore_two] at low
  omega

theorem diameter_lower (h : G.diameter ≤ k) (hd : 3 ≤ G.maxDegree) :
    Nat.clog (G.maxDegree-1) ((G.order * (G.maxDegree-2) + 2) ⌈/⌉ G.maxDegree) ≤ k := by
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right (G.maxDegree-2) (G.moore_bound h)) 2
  rw [undirectedMoore_geometric _ _ (by omega)] at le
  exact (Nat.clog_le_iff_le_pow (by omega)).mpr ((ceilDiv_le_iff_le_mul (by omega)).mpr le)

end UGraph
end Xu
