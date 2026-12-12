import XuGraph.Chapter01.Graphs
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Ring

open Finset
namespace Xu

variable {V E : Type*} [Fintype E] [DecidableEq V]

namespace DGraph

variable (D : DGraph V E)

def outDegree (x : V) : ℕ := ∑ a, if D.tail a = x then 1 else 0

def inDegree (x : V) : ℕ := ∑ a, if D.head a = x then 1 else 0

def degree (x : V) := D.outDegree x + D.inDegree x

def BalancedAt (x : V) : Prop := D.outDegree x = D.inDegree x

def Balanced : Prop := ∀ x, D.BalancedAt x

def Regular (k : ℕ) : Prop := ∀ x, D.outDegree x = k ∧ D.inDegree x = k

variable [Fintype V]

theorem degree_sums :
    (∑ x, D.outDegree x) = D.size ∧ (∑ x, D.inDegree x) = D.size := by
  constructor
  · unfold outDegree
    rw [sum_comm]
    simp [size]
  · unfold inDegree
    rw [sum_comm]
    simp [size]

theorem sum_degree : (∑ x, D.degree x) = 2 * D.size := by
  simp only [degree, sum_add_distrib, D.degree_sums.1, D.degree_sums.2, two_mul]

end DGraph

namespace UGraph

def multiplicity (x : V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun y z => (if y = x then 1 else 0) + (if z = x then 1 else 0),
    fun _ _ => add_comm _ _⟩

theorem loop_multiplicity (x : V) : multiplicity x s(x, x) = 2 := by
  simp [multiplicity]

variable (G : UGraph V E)

def degree (x : V) : ℕ := ∑ e, multiplicity x (G.ends e)

def Isolated (x : V) : Prop := G.degree x = 0

def EvenGraph : Prop := ∀ x, Even (G.degree x)

def Regular (k : ℕ) : Prop := ∀ x, G.degree x = k

def Cubic : Prop := G.Regular 3

def edgeDegree (e : E) : ℕ :=
  Sym2.lift ⟨fun x y => G.degree x + G.degree y - 2,
    fun _ _ => congrArg (· - 2) (Nat.add_comm _ _)⟩ (G.ends e)

def EdgeRegular : Prop := ∀ e f, G.edgeDegree e = G.edgeDegree f

theorem Regular.edgeRegular {k : ℕ} (h : G.Regular k) : G.EdgeRegular := by
  have eq (e : E) : G.edgeDegree e = k + k - 2 := by
    unfold edgeDegree
    induction G.ends e using Sym2.inductionOn with
    | _ x y => simp [h x, h y]
  exact fun e f => (eq e).trans (eq f).symm

variable [Fintype V]

theorem multiplicity_sum (p : Sym2 V) : (∑ x, multiplicity x p) = 2 := by
  induction p using Sym2.inductionOn with
  | _ x y => simp [multiplicity, sum_add_distrib]

theorem handshaking : (∑ x, G.degree x) = 2 * G.size := by
  unfold degree
  rw [sum_comm]
  simp [multiplicity_sum, size, mul_comm]

theorem even_odd_degree_count : Even #{x | Odd (G.degree x)} := by
  rw [← even_sum_iff_even_card_odd, G.handshaking]
  exact even_two_mul _

theorem regular_count {k : ℕ} (h : G.Regular k) : G.order * k = 2 * G.size := by
  unfold Regular at h
  simpa [h, order] using G.handshaking

theorem odd_regular_even_order {k : ℕ} (hk : Odd k) (h : G.Regular k) : Even G.order := by
  unfold Regular at h
  simpa [h, hk, order] using G.even_odd_degree_count

end UGraph

theorem DGraph.underlying_degree (D : DGraph V E) (x : V) :
    D.underlying.degree x = D.degree x := by
  simp [DGraph.underlying, UGraph.degree, UGraph.multiplicity, DGraph.degree,
    DGraph.outDegree, DGraph.inDegree, sum_add_distrib]

end Xu
