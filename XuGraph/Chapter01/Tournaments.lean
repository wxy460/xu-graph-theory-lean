import Mathlib.Algebra.BigOperators.Ring.Finset
import XuGraph.Chapter01.Extrema
import Mathlib.Tactic.Linarith

namespace Xu
open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem UGraph.simple_degree (G : UGraph V E) (h : G.Simple) (x : V)
    [DecidableRel (G.toSimpleGraph h).Adj] :
    G.degree x = (G.toSimpleGraph h).degree x := by
  classical
  have mult (e : E) :
      multiplicity x (G.ends e) = ∑ y, if G.ends e = s(x, y) then 1 else 0 := by
    have ne := h.1 e
    unfold Loop at ne
    generalize G.ends e = p at ne ⊢
    induction p using Sym2.inductionOn with
    | _ a b =>
      change a ≠ b at ne
      by_cases ha : a = x
      · subst a
        simp [multiplicity, Ne.symm ne]
      by_cases hb : b = x
      · subst b
        simp [multiplicity, ha]
      simp [multiplicity, ha, hb]
  unfold degree
  simp_rw [mult]
  rw [sum_comm, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]
  apply sum_congr rfl
  intro y _
  by_cases xy : (G.toSimpleGraph h).Adj x y
  · rw [if_pos xy]
    obtain ⟨e, he⟩ := xy
    simp [← he, h.2.eq_iff]
  rw [if_neg xy]
  exact sum_eq_zero fun e _ => if_neg (fun eq => xy ⟨e, eq⟩)

theorem UGraph.complete_degree (G : UGraph V E) (h : G.Complete) (x : V) :
    G.degree x = G.order - 1 := by
  classical
  let H := G.toSimpleGraph h.1
  have same : H.neighborFinset x = univ.erase x := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, mem_erase]
    exact ⟨fun a => ⟨a.ne.symm, mem_univ _⟩, fun a => h.2 x y a.1.symm⟩
  rw [G.simple_degree h.1, ← SimpleGraph.card_neighborFinset_eq_degree, same,
    card_erase_of_mem (mem_univ x), card_univ]
  rfl

namespace DGraph
variable (D : DGraph V E) (h : D.Tournament)
include h

theorem tournament_degree (x : V) :
    D.outDegree x + D.inDegree x = D.order - 1 :=
  (D.underlying_degree x).symm.trans (D.underlying.complete_degree h x)

theorem regular_tournament {k : ℕ} (hk : D.Regular k) : D.order = 2*k + 1 := by
  obtain ⟨x⟩ := D.vertices
  have pos : 0 < D.order := Fintype.card_pos_iff.mpr D.vertices
  have deg := D.tournament_degree h x
  rw [(hk x).1, (hk x).2] at deg
  omega

theorem tournament_size : 2 * D.size = D.order * (D.order - 1) :=
  (D.sum_degree).symm.trans (by simp [degree, D.tournament_degree h, order])

theorem squares (m : ℕ) (hm : D.order - 1 ≤ m) :
    (∑ x, (m - D.outDegree x)^2) + m * (2 * D.size) =
    (∑ x, (D.outDegree x)^2) + D.order * m^2 := by
  have each (x : V) :
      (m - D.outDegree x)^2 + m * (2 * D.outDegree x) = D.outDegree x ^ 2 + m^2 := by
    have a := D.tournament_degree h x
    have b : m - D.outDegree x + D.outDegree x = m := by omega
    nlinarith [congrArg (fun z : ℕ => z^2) b, congrArg (fun z => z * D.outDegree x) b]
  have eq := sum_congr (s₁ := univ) rfl (fun x _ => each x)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, D.degree_sums.1, sum_const,
    card_univ, smul_eq_mul] at eq
  exact eq

theorem tournament_squares :
    (∑ x, D.outDegree x ^ 2) = (∑ x, D.inDegree x ^ 2) ∧
    (∑ x, D.outDegree x ^ 2) = (∑ x, (D.order - D.outDegree x)^2) - D.order^2 := by
  constructor
  · have eq := D.squares h (D.order - 1) le_rfl
    have same (x : V) : D.order - 1 - D.outDegree x = D.inDegree x := by
      have := D.tournament_degree h x
      omega
    simp_rw [same] at eq
    rw [D.tournament_size h, show (D.order - 1) * (D.order * (D.order - 1)) =
      D.order * (D.order - 1)^2 by ring] at eq
    exact (Nat.add_right_cancel eq).symm
  · have eq := D.squares h D.order (Nat.sub_le _ _)
    have pos : 0 < D.order := Fintype.card_pos_iff.mpr D.vertices
    have size : D.order * D.order^2 = D.order^2 + D.order * (2 * D.size) := by
      rw [D.tournament_size h]
      have a : D.order = D.order - 1 + 1 := by omega
      calc
        _ = D.order^2 * (D.order - 1 + 1) := by rw [← a]; ring
        _ = _ := by ring
    rw [size] at eq
    omega

end DGraph
end Xu
