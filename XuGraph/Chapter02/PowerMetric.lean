import XuGraph.Chapter02.TreeMedian
import XuGraph.Chapter01.LineObstructions
import Mathlib.Algebra.Order.Floor.Div

namespace Xu
variable {V E : Type*} {x y : V}

theorem Chain.break_bound {R : E → V → V → Prop} (p : Chain R x y)
    {n m : ℕ} (le : p.length ≤ n + m) :
    ∃ u, distance R x u ≤ n ∧ distance R u y ≤ m := by
  induction n generalizing x with
  | zero =>
    rw [zero_add] at le
    exact ⟨x,by simp [distance_self],distance_le_iff.mpr ⟨p,le⟩⟩
  | succ n ih =>
    cases p with
    | nil => exact ⟨y,by simp [distance_self],by simp [distance_self]⟩
    | @cons x z y e h p =>
      change p.length + 1 ≤ n+1 + m at le
      obtain ⟨u,a,b⟩ := ih p (by omega)
      refine ⟨u,(triangle R x z u).trans ?_,b⟩
      rw [Nat.cast_succ,add_comm (n : ℕ∞)]
      exact add_le_add (distance_one.mpr (Or.inr ⟨e,h⟩)) a

namespace UGraph
variable (G : UGraph V E) {n k : ℕ}

noncomputable def powerGraph (n : ℕ) : UGraph V (G.power n).edgeSet :=
  @asGraph _ G.vertices (G.power n)

theorem power_adj : (G.powerGraph n).Adj x y ↔ x ≠ y ∧ G.distance x y ≤ n := by
  haveI := G.vertices
  rw [powerGraph,asGraph_adj]
  change 0 < G.distance x y ∧ _ ↔ _
  rw [pos_iff_ne_zero,UGraph.distance,ne_eq,Chain.distance_zero]

theorem expand_power (p : (G.powerGraph n).Walk x y) :
    G.distance x y ≤ ↑(p.length * n) := by
  induction p with
  | nil => simp [UGraph.distance,Chain.distance_self]
  | @cons x z y e h p ih =>
    change G.distance x y ≤ ↑((p.length+1) * n)
    rw [Nat.succ_mul,Nat.cast_add,add_comm]
    exact (Chain.triangle G.step x z y).trans (add_le_add
      (G.power_adj.mp (show (G.powerGraph n).Adj x z from ⟨e,h⟩)).2 ih)

theorem power_distance_le :
    (G.powerGraph n).distance x y ≤ k ↔ G.distance x y ≤ ↑(k*n) := by
  constructor
  · intro h
    obtain ⟨p,m⟩ := Chain.distance_le_iff.mp h
    exact (G.expand_power p).trans (ENat.coe_le_coe.mpr (Nat.mul_le_mul_right _ m))
  induction k generalizing x with
  | zero =>
    simp only [UGraph.distance,Nat.zero_mul,Nat.cast_zero,nonpos_iff_eq_zero,Chain.distance_zero]
    exact id
  | succ k ih =>
    intro h
    rw [Nat.succ_mul,Nat.add_comm] at h
    obtain ⟨p,m⟩ := Chain.distance_le_iff.mp h
    obtain ⟨u,a,b⟩ := p.break_bound m
    have one : (G.powerGraph n).distance x u ≤ 1 := by
      apply Chain.distance_one.mpr
      by_cases e : x = u
      · exact Or.inl e
      exact Or.inr (G.power_adj.mpr ⟨e,a⟩)
    rw [Nat.cast_succ,add_comm]
    exact (Chain.triangle (G.powerGraph n).step x u y).trans (add_le_add one (ih b))

theorem power_distance (c : G.Connected) (n : ℕ) (pos : 0 < n) (x y : V) :
    (G.powerGraph n).distance x y = ↑(G.steps x y ⌈/⌉ n) := by
  have le (k : ℕ) : (G.powerGraph n).distance x y ≤ k ↔ G.steps x y ⌈/⌉ n ≤ k := by
    rw [G.power_distance_le,← G.steps_distance c,ENat.coe_le_coe,ceilDiv_le_iff_le_mul pos,Nat.mul_comm k n]
  have a := (le _).mpr le_rfl
  obtain ⟨p,_⟩ := Chain.distance_le_iff.mp a
  obtain ⟨q,eq⟩ := Chain.realized (show Nonempty ((G.powerGraph n).Walk x y) from ⟨p⟩)
  exact le_antisymm a ((ENat.coe_le_coe.mpr ((le _).mp eq.symm.le)).trans_eq eq)

theorem power_diameter (c : G.Connected) (n : ℕ) (pos : 0 < n)
    (h : G.distance x y = G.diameter) :
    (G.powerGraph n).distance x y = (G.powerGraph n).diameter ∧
      (G.powerGraph n).diameter = ↑(G.diameter.toNat ⌈/⌉ n) := by
  have eq : (G.powerGraph n).distance x y = ↑(G.diameter.toNat ⌈/⌉ n) := by
    rw [G.power_distance c n pos,steps,h]
  have top : (G.powerGraph n).diameter ≤ (G.powerGraph n).distance x y := by
    rw [G.power_distance c n pos]
    apply Chain.diameter_le.mpr
    intro u v
    change (G.powerGraph n).distance u v ≤ _
    rw [G.power_distance_le]
    have bound := (ceilDiv_le_iff_le_mul pos).mp (le_refl (G.steps x y ⌈/⌉ n))
    rw [Nat.mul_comm n,← ENat.coe_le_coe,G.steps_distance c,h] at bound
    exact (Chain.distance_le_diameter G.step u v).trans bound
  have e := le_antisymm (Chain.distance_le_diameter (G.powerGraph n).step x y) top
  exact ⟨e,e.symm.trans eq⟩

theorem power_diameter_eq [Fintype V] (c : G.Connected) (n : ℕ) (pos : 0 < n) :
    (G.powerGraph n).diameter = ↑(G.diameter.toNat ⌈/⌉ n) := by
  obtain ⟨x,y,e⟩ := Chain.diametral G.step G.vertices
  exact (G.power_diameter c n pos (x := x) (y := y) e).2

end UGraph
end Xu
