import XuGraph.Chapter02.PrimCover

namespace Xu
open Finset

namespace Complexity

def CostBound {I : Type*} (time order size : I → ℕ) (bound : ℕ → ℕ → ℕ) :=
  ∀ x, time x ≤ bound (order x) (size x)

def PolynomialAlgorithm {I : Type*} (time order size : I → ℕ) :=
  ∃ (c k : ℕ), CostBound time order size fun n m => c * (n + m + 1) ^ k

def primStage (n k : ℕ) := (n-k)+(n-k)+(k-1)+2

def primLoop (n : ℕ) := ∑ i ∈ range (n-1), primStage n (i+1)

def primTotal (n : ℕ) := (n+3) + primLoop n + (n-1)

theorem prim_loop {n : ℕ} (positive : 0 < n) : 2 * primLoop n + n + 2 = 3*n^2 := by
  have s : primLoop n + (∑ i ∈ range (n-1), i) = (n-1)*(2*n) := by
    unfold primLoop
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range (n-1), 2*n := sum_congr rfl fun i m => by
        have := mem_range.mp m
        unfold primStage
        omega
      _ = _ := by simp
  have t := sum_range_id_mul_two (n-1)
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel] at t s
    cases n with
    | zero => norm_num at t s ⊢; omega
    | succ n =>
      rw [Nat.add_sub_cancel] at t
      nlinarith

theorem prim_total {n : ℕ} (positive : 0 < n) : 2 * primTotal n = 3*n^2+3*n+2 := by
  have := prim_loop positive
  unfold primTotal
  omega

theorem printed_count {n : ℕ} (positive : 0 < n) :
    3*n^2+3*n-2 = 2*(primLoop n+2*n) ∧
    3*n^2+7*n+2 = 2*(primTotal n+2*n) ∧ primLoop n < primLoop n + 2*n := by
  have := prim_loop positive
  have := prim_total positive
  omega

theorem small_count : primLoop 2 = 4 ∧ primTotal 2 = 10 ∧
    primLoop 7 = 69 ∧ primTotal 7 = 85 := by decide

theorem quadratic {n : ℕ} (positive : 0 < n) : primTotal n ≤ 4*n^2 := by
  have := prim_total positive
  nlinarith

theorem prim_polynomial {I : Type*} (order size time : I → ℕ)
    (positive : ∀ x, 0 < order x) (count : ∀ x, time x ≤ primTotal (order x)) :
    PolynomialAlgorithm time order size := by
  refine ⟨4,2,fun x => (count x).trans ((quadratic (positive x)).trans ?_)⟩
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : order x ≤ order x + size x + 1) 2)

end Complexity

namespace DGraph
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
  [LinearOrder W] (D : DGraph V E) (w : E → W) (es : List E)

theorem prim_exchange (all : ∀ e, e ∈ es) {S : Finset V} {a : E} {T : Finset E}
    (pick : D.primPick w es S = some a) (t : D.underlying.SpanningTree T) (out : a ∉ T) :
    ∃ b ∈ T, b ∈ D.underlying.cut S ∧ w a ≤ w b ∧
      D.underlying.SpanningTree (insert a (T.erase b)) := by
  have l := D.prim_light w es all pick
  obtain ⟨b,m,g,h⟩ := D.underlying.exchange_cut t out l.1
  exact ⟨b,m,g,l.2 b g,h⟩

end DGraph
end Xu
