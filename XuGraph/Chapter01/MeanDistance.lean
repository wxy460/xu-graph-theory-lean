import XuGraph.Chapter01.CycleDistance
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Xu
open Finset
variable {V : Type*} [Fintype V] {n : ℕ}

noncomputable def distanceSum (d : V → V → ℕ∞) : ℕ := ∑ x, ∑ y, (d x y).toNat

def HasMeanDistance (d : V → V → ℕ∞) (m : ℚ) :=
  1 < Fintype.card V ∧ (∀ x y, d x y ≠ ⊤) ∧
  (distanceSum d : ℚ) / (Fintype.card V * (Fintype.card V - 1 : ℚ)) = m

theorem mean_iff {d : V → V → ℕ∞} {m : ℚ} (hn : 0 < n) (card : Fintype.card V = n+1)
    (h : ∀ x y, d x y ≠ ⊤) :
    HasMeanDistance d m ↔ (distanceSum d : ℚ) = m * ((n+1 : ℚ) * n) := by
  have pos : 0 < (n : ℚ) := by exact_mod_cast hn
  rw [HasMeanDistance,card,and_iff_right (by omega : 1 < n+1),and_iff_right h,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right,div_eq_iff (by positivity)]

theorem complete_mean {E : Type*} (G : UGraph V E) (h : G.Complete) [Nontrivial V] :
    HasMeanDistance G.distance 1 := by
  classical
  have c := Fintype.one_lt_card (α := V)
  have dist (x y : V) : G.distance x y = if x = y then 0 else 1 := by
    split
    · exact Chain.distance_zero.mpr (by assumption)
    · rename_i ne
      have le : G.distance x y ≤ 1 := Chain.distance_one.mpr (.inr (h.2 x y ne))
      exact le_antisymm le (le_of_not_gt (fun lt => ne
        (Chain.distance_zero.mp (ENat.lt_one_iff_eq_zero.mp lt))))
  have sum : distanceSum G.distance = Fintype.card V * (Fintype.card V - 1) := by
    have row (x : V) : ∑ y, (G.distance x y).toNat = Fintype.card V - 1 := by
      rw [← card_univ,← card_erase_of_mem (mem_univ x),← filter_ne',card_filter]
      apply sum_congr rfl
      intro y _
      by_cases e : x = y
      · simp [dist,e]
      · simp [dist,e,Ne.symm e]
    simp [distanceSum,row]
  have one : (1 : ℚ) < Fintype.card V := by exact_mod_cast c
  refine ⟨c,fun x y => by rw [dist]; split <;> simp,?_⟩
  rw [sum,Nat.cast_mul,Nat.cast_sub c.le,Nat.cast_one,div_self (mul_ne_zero (by linarith) (by linarith))]

theorem cyclic_sum (f : ℕ → ℕ) (d : Fin (n+1) → Fin (n+1) → ℕ∞)
    (h : ∀ x y, d x y = f (y-x).val) :
    distanceSum d = (n+1) * ∑ i ∈ range (n+1), f i := by
  have row (x : Fin (n+1)) : ∑ y, (d x y).toNat = ∑ i ∈ range (n+1), f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (Equiv.subRight x)
    intro y
    rw [h,ENat.toNat_coe]
    rfl
  simp [distanceSum,row]

theorem DGraph.cycle_mean (hn : 0 < n) :
    HasMeanDistance (cycleGraph n).distance ((n+1 : ℚ)/2) := by
  rw [mean_iff hn (Fintype.card_fin _) (by intro x y; rw [cycle_distance]; exact ENat.coe_ne_top _)]
  rw [cyclic_sum id _ cycle_distance,Nat.cast_mul]
  have eq := sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at eq
  have h : ((∑ i ∈ range (n+1), i : ℕ) : ℚ) * 2 = (n+1 : ℚ)*n := by exact_mod_cast eq
  simp only [id_eq,Nat.cast_add,Nat.cast_one]
  linear_combination ((n+1 : ℚ)/2) * h

theorem circular_sum (a b : ℕ) (lo : b ≤ a) (hi : a ≤ b+1) :
    (∑ i ∈ range (a+1+b), circular (a+1+b) i)*2 = (a+1)*a + (b+1)*b := by
  have first : ∑ i ∈ range (a+1), circular (a+1+b) i = ∑ i ∈ range (a+1), i := by
    apply sum_congr rfl
    intro i hi'
    have := mem_range.mp hi'
    exact min_eq_left (by omega)
  have last : ∑ i ∈ range b, circular (a+1+b) (a+1+i) = ∑ i ∈ range (b+1), i := by
    rw [sum_range_succ',add_zero,← sum_range_reflect (fun i => i+1) b]
    apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    unfold circular
    omega
  rw [sum_range_add,first,last,add_mul,sum_range_id_mul_two,sum_range_id_mul_two,
    Nat.add_sub_cancel,Nat.add_sub_cancel]

theorem UGraph.cycle_mean (hn : 0 < n) :
    HasMeanDistance (cycleGraph n).distance
      (if Even (n+1) then (n+1 : ℚ)^2 / (4*(n+1 : ℚ)-4) else (n+1+1 : ℚ)/4) := by
  rw [mean_iff hn (Fintype.card_fin _) (by intro x y; rw [cycle_distance]; exact ENat.coe_ne_top _)]
  rw [cyclic_sum (circular (n+1)) _ cycle_distance,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hs := circular_sum ((n+1)/2) (n/2) (by omega) (by omega)
  rw [show (n+1)/2+1+n/2 = n+1 by omega] at hs
  let s := ∑ i ∈ range (n+1), circular (n+1) i
  change s*2 = _ at hs
  split
  · rename_i even
    obtain ⟨k,hk⟩ := even
    rw [show (n+1)/2 = k by omega,show n/2+1 = k by omega] at hs
    have e : 4*s = (n+1)^2 := by nlinarith [show n/2+1=k by omega]
    have eq : (4:ℚ) * s = (n+1 : ℚ)^2 := by exact_mod_cast e
    have pos : (0 : ℚ) < n := by exact_mod_cast hn
    rw [show 4*(n+1 : ℚ)-4 = 4*n by ring]
    field_simp
    nlinarith [congrArg (fun t : ℚ => (n+1)*t) eq]
  · rename_i odd
    have he : (n+1)/2 = n/2 := by
      by_contra ne
      exact odd ⟨(n+1)/2,by omega⟩
    rw [he] at hs
    have e : 4*s = (n+2)*n := by nlinarith [show n/2+n/2=n by omega]
    have eq : (4:ℚ) * s = (n+2 : ℚ)*n := by exact_mod_cast e
    nlinarith [congrArg (fun t : ℚ => (n+1)*t) eq]


namespace UGraph

variable [Nonempty V]

def starGraph (V : Type*) [Nonempty V] := completeBipartite Unit V

omit [Fintype V] in
theorem star_distance [DecidableEq V] (x y : V) :
    (starGraph V).distance (.inl ()) (.inr x) = 1 ∧
    (starGraph V).distance (.inr x) (.inr y) = (if x = y then 0 else 2) := by
  let G := starGraph V
  have one (z : V) : G.distance (.inl ()) (.inr z) = 1 := by
    have le : G.distance (.inl ()) (.inr z) ≤ 1 :=
      Chain.distance_one.mpr (.inr ⟨((),z),rfl⟩)
    refine le_antisymm le (le_of_not_gt ?_)
    intro h
    have emp : (Sum.inl () : Unit ⊕ V) = .inr z :=
      Chain.distance_zero.mp (ENat.lt_one_iff_eq_zero.mp h)
    cases emp
  refine ⟨one x,?_⟩
  by_cases ne : x = y
  · rw [if_pos ne,ne]; exact Chain.distance_self ..
  rw [if_neg ne]
  have le : G.distance (.inr x) (.inr y) ≤ 1 + 1 :=
    (Chain.triangle _ _ (Sum.inl () : Unit ⊕ V) _).trans
      (add_le_add ((G.distance_symm _ _).trans (one x)).le (one y).le)
  rw [show (2 : ℕ∞) = 1+1 by norm_num]
  refine le_antisymm le (le_of_not_gt ?_)
  intro h
  obtain ⟨a,e⟩ := (Chain.distance_one.mp ((ENat.lt_add_one_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mp h)).resolve_left
    (fun eq => ne (Sum.inr.inj eq))
  change s(Sum.inl (),Sum.inr a.2) = s(Sum.inr x,Sum.inr y) at e
  rcases Sym2.eq_iff.mp e with ⟨e,_⟩ | ⟨e,_⟩ <;> cases e

theorem star_mean : HasMeanDistance (starGraph V).distance
    ((2 : ℚ)*Fintype.card V / (Fintype.card V + 1 : ℚ)) := by
  classical
  let G := starGraph V
  have one (z : V) : G.distance (.inl ()) (.inr z) = 1 := (star_distance z z).1
  have symm (z : V) : G.distance (.inr z) (.inl ()) = 1 := (G.distance_symm _ _).trans (one z)
  have leaves (x y : V) : G.distance (.inr x) (.inr y) = if x = y then 0 else 2 :=
    (star_distance x y).2
  have self : G.distance (.inl ()) (.inl ()) = 0 := Chain.distance_self ..
  have finite (u v : Unit ⊕ V) : G.distance u v ≠ ⊤ := by
    rcases u with ⟨⟩ | u <;> rcases v with ⟨⟩ | v
    · simp [self]
    · simp [one]
    · simp [symm]
    · rw [leaves]; split <;> norm_num
  have row (x : V) :
      (∑ y : V, (G.distance (.inr x) (.inr y)).toNat) = (Fintype.card V-1)*2 := by
    calc
      _ = ∑ y ∈ univ.erase x, 2 := by
        rw [← filter_ne',sum_filter]
        apply sum_congr rfl
        intro y _
        rw [leaves]
        by_cases e : x = y
        · simp [e]
        · simp [e,Ne.symm e]
      _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul]
  have count : distanceSum G.distance = 2 * Fintype.card V * Fintype.card V := by
    simp only [distanceSum,Fintype.sum_sum_type,Fintype.sum_unique,row]
    simp only [show (default : Unit) = () from rfl,self,one,symm,ENat.toNat_zero,ENat.toNat_one,
      sum_const,card_univ,smul_eq_mul]
    have pos := Fintype.card_pos (α := V)
    nlinarith [show Fintype.card V - 1 + 1 = Fintype.card V by omega]
  have c : Fintype.card (Unit ⊕ V) = Fintype.card V + 1 := by simp [add_comm]
  rw [mean_iff Fintype.card_pos c finite,count]
  push_cast
  field_simp

end UGraph
end Xu
