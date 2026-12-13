import XuGraph.Chapter04.PostalOptimal
import XuGraph.Chapter04.OppositeRoutes

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) {x y : V}

structure Shipment where
  start : V
  stop : V
  path : D.DirectedWalk start stop
  simple : path.Simple

def cargo (L : List D.Shipment) := L.flatMap (fun t => t.path.edges)

variable [Fintype E] [Fintype V] [DecidableEq V]

theorem shipment_path (a b : V → ℕ) (n : E → ℕ) (e : 0 < a x)
    (h : ∀ v, D.divergence (fun i => (n i : ℝ)) v = ↑(a v) - (b v : ℝ)) :
    ∃ y, 0 < b y ∧ ∃ p : D.DirectedWalk x y, p.Simple ∧ ∀ i ∈ p.edges, 0 < n i := by
  let S := {v | D.Via (fun i => 0 < n i) x v}
  have k : ∃ y ∈ S, 0 < b y := by
    by_contra bad
    have z (v) (m : v ∈ S.toFinset) : b v = 0 :=
      Nat.eq_zero_of_not_pos fun t => bad ⟨v,Set.mem_toFinset.mp m,t⟩
    let g (i) : ℝ := n i
    have pos : 0 < ∑ v ∈ S.toFinset, D.divergence g v := by
      have sum (v) (m : v ∈ S.toFinset) : D.divergence g v = a v := by
        unfold g; rw [h,z v m,Nat.cast_zero,sub_zero]
      rw [sum_congr rfl sum]
      exact sum_pos' (fun i _ => Nat.cast_nonneg _) ⟨x,Set.mem_toFinset.mpr
        (show D.Via (fun i => 0 < n i) x x from .refl),Nat.cast_pos.mpr e⟩
    have empty : D.outWeight g S = 0 := by
      apply sum_eq_zero
      intro i _
      split
      next left =>
        have t : n i = 0 := Nat.eq_zero_of_not_pos fun p => left.2
          (Relation.ReflTransGen.tail left.1 ⟨i,p,rfl⟩)
        exact (congrArg Nat.cast t).trans Nat.cast_zero
      rfl
    have nonneg : 0 ≤ D.inWeight g S := by
      apply sum_nonneg
      intro i _
      split
      · exact Nat.cast_nonneg _
      exact le_rfl
    rw [D.total_divergence,empty] at pos
    exact (sub_pos.mp pos).not_ge nonneg
  obtain ⟨y,m,t⟩ := k
  exact ⟨y,t,D.via_simple _ m⟩

variable [DecidableEq E]

omit [Fintype V] in
theorem count_divergence (p : D.DirectedWalk x y) (v : V) :
    D.divergence (fun i => ↑(p.edges.count i)) v =
      (if x = v then 1 else 0) - (if y = v then 1 else 0) := by
  rw [← D.telescope_walk p 1 v,Chain.count_weight,divergence]
  apply sum_congr rfl
  intro i _
  rw [contribution,nsmul_eq_mul,mul_sub]
  simp [mul_ite]

omit [Fintype V] in
theorem remove_shipment (a b : V → ℕ) (n : E → ℕ) (e : 0 < a x) (t : 0 < b y)
    (h : ∀ v, D.divergence (fun i => (n i : ℝ)) v = ↑(a v) - (b v : ℝ))
    (p : D.DirectedWalk x y) (le : ∀ i, p.edges.count i ≤ n i) (v : V) :
    D.divergence (fun i => ↑(n i - p.edges.count i)) v =
      ((a v - if x = v then 1 else 0 : ℕ) : ℝ) - ↑(b v - if y = v then 1 else 0 : ℕ) := by
  have s : (if x = v then 1 else 0) ≤ a v := by split;subst v;exact e;exact Nat.zero_le _
  have r : (if y = v then 1 else 0) ≤ b v := by split;subst v;exact t;exact Nat.zero_le _
  simp only [Nat.cast_sub (le _),D.divergence_sub,h,D.count_divergence,Nat.cast_sub s,
    Nat.cast_sub r,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

def SplitsAs (a b : V → ℕ) (n : E → ℕ) (L : List D.Shipment) :=
  (∀ v, (L.map Shipment.start).count v = a v) ∧
  (∀ v, (L.map Shipment.stop).count v = b v) ∧
  ∀ i, (D.cargo L).count i = n i

end Xu.DGraph
