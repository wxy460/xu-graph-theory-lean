import XuGraph.Chapter01.Center
import XuGraph.Chapter01.WalkExamples
import XuGraph.Chapter01.Networks
import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Fin.Basic

namespace Xu
open Finset
variable {V E : Type*} {n : ℕ}

def DGraph.cycleGraph (n : ℕ) : DGraph (Fin (n+1)) (Fin (n+1)) :=
  ⟨inferInstance,fun e => (e,e+1)⟩

def DGraph.pathGraph (n : ℕ) : DGraph (Fin (n+1)) (Fin n) :=
  ⟨inferInstance,fun e => (e.castSucc,e.succ)⟩

theorem DGraph.path_diameter (hn : 0 < n) : (pathGraph n).diameter = ⊤ := by
  by_contra ne
  have reach := ((pathGraph n).diameter_finite.mp ne) (Fin.last n) 0
  rcases reach.cases_head with e | ⟨y,⟨a,h⟩,_⟩
  · have := congrArg Fin.val e
    simp at this
    omega
  exact (Fin.castSucc_lt_last a).ne (congrArg Prod.fst h)

theorem UGraph.path_diameter (n : ℕ) : (pathGraph n).diameter = n := by
  let G := pathGraph n
  have fromZero (x : Fin (n+1)) : Relation.ReflTransGen G.Adj 0 x := by
    induction x using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact ih.tail ⟨k,rfl⟩
  have conn : G.Connected := fun u v => (Relation.ReflTransGen.symmetric
    (r := G.Adj) (fun _ _ a => G.adj_symm a) (fromZero u)).trans (fromZero v)
  refine le_antisymm ?_ ?_
  · have upper := Chain.diameter_bound (Chain.diameter_finite.mp (G.diameter_finite.mpr conn))
    simpa [G,diameter] using upper
  · have step : ∀ x y, G.Adj x y → x.val ≤ y.val + 1 := by
      rintro x y ⟨e,h⟩
      change s(e.castSucc,e.succ) = s(x,y) at h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      omega
    have lo := G.level_lower_bound Fin.val step (Fin.last n) 0
    simp only [Fin.val_last,Fin.val_zero,Nat.sub_zero] at lo
    exact lo.trans (Chain.distance_le_diameter _ _ _)

open scoped Fin.NatCast in
private theorem goAround {R : E → Fin (n+1) → Fin (n+1) → Prop}
    (step : ∀ z, ∃ a, R a z (z+1)) (x y : Fin (n+1)) :
    Chain.distance R x y ≤ ((y-x).val : ℕ∞) := by
  have go (k : ℕ) : Chain.distance R x (x+(Nat.cast k : Fin (n+1))) ≤ (k : ℕ∞) := by
    induction k with
    | zero => simp [Chain.distance_self]
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc,Nat.cast_succ]
      exact (Chain.triangle _ x (x+(Nat.cast k : Fin (n+1))) _).trans (add_le_add ih (Chain.distance_one.mpr (.inr (step _))))
  simpa using go (y-x).val

theorem DGraph.cycle_distance (x y : Fin (n+1)) :
    (cycleGraph n).distance x y = (y-x).val := by
  refine le_antisymm (goAround (fun z => ⟨z,rfl⟩) x y) ?_
  apply le_iInf
  intro p
  rw [ENat.coe_le_coe]
  induction p with
  | nil => simp
  | @cons a b c e step p ih =>
    have h : b = a+1 := by
      change (e,e+1) = (a,b) at step
      cases step
      rfl
    rw [show c-a = (c-b)+1 by rw [h]; abel,Fin.val_add_one]
    change _ ≤ p.length + 1
    split <;> omega

theorem DGraph.cycle_diameter (n : ℕ) : (cycleGraph n).diameter = n := by
  have le (x y : Fin (n+1)) : (cycleGraph n).distance x y ≤ n := by
    rw [cycle_distance,ENat.coe_le_coe]; exact Nat.le_of_lt_succ (Fin.isLt _)
  refine le_antisymm (Chain.diameter_le.mpr le) ?_
  have h : (cycleGraph n).distance 0 (Fin.last n) ≤ (cycleGraph n).diameter :=
    Chain.distance_le_diameter _ _ _
  simpa [cycle_distance] using h

def circular (n i : ℕ) := min i (n-i)

private theorem circular_step (a : Fin (n+1)) :
    circular (n+1) a.val ≤ circular (n+1) (a+1).val + 1 ∧
    circular (n+1) (a+1).val ≤ circular (n+1) a.val + 1 := by
  unfold circular
  rw [Fin.val_add_one]
  split
  · subst a
    rw [Fin.val_last]
    omega
  · omega

theorem UGraph.cycle_distance (x y : Fin (n+1)) :
    (cycleGraph n).distance x y = ↑(circular (n+1) (y-x).val) := by
  let G := cycleGraph n
  have upper (u v : Fin (n+1)) : G.distance u v ≤ ((v-u).val : ℕ∞) :=
    goAround (fun z => ⟨z,rfl⟩) u v
  have step (u v : Fin (n+1)) (a : G.Adj u v) :
      circular (n+1) (y-u).val ≤ circular (n+1) (y-v).val + 1 := by
    obtain ⟨e,h⟩ := a
    change s(e,e+1) = s(u,v) at h
    have t := circular_step (y-(e+1))
    rw [show y-(e+1)+1 = y-e by abel] at t
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact t.2
    · exact t.1
  apply le_antisymm
  · have other := (G.distance_symm x y).trans_le (upper y x)
    rw [show x-y = -(y-x) by abel,Fin.val_neg] at other
    unfold circular
    rw [min_def]; split
    · exact upper x y
    · exact other.trans (ENat.coe_le_coe.mpr (by split <;> omega))
  · have t := G.level_lower_bound _ step x y
    simpa [circular,G] using t

theorem UGraph.cycle_diameter (n : ℕ) :
    (cycleGraph n).diameter = ↑((n+1)/2 : ℕ) := by
  have le (x y : Fin (n+1)) : (cycleGraph n).distance x y ≤ ↑((n+1)/2 : ℕ) := by
    rw [cycle_distance,ENat.coe_le_coe,circular]
    omega
  refine le_antisymm (Chain.diameter_le.mpr le) ?_
  let y : Fin (n+1) := ⟨(n+1)/2,by omega⟩
  have h : (cycleGraph n).distance 0 y ≤ (cycleGraph n).diameter :=
    Chain.distance_le_diameter _ _ _
  rw [cycle_distance,sub_zero,circular,min_eq_left (by dsimp [y];omega)] at h
  exact h

end Xu
