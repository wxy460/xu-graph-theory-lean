import Mathlib.Data.Nat.Dist
import XuGraph.Chapter01.Examples
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Finset.SymmDiff

open Finset SimpleGraph
open scoped symmDiff

namespace Xu
variable {n i k : ℕ}

def diffGraph (n i : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj x y := x ≠ y ∧ #(x ∆ y) = i
  symm := fun _ _ h => ⟨h.1.symm, by rw [symmDiff_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n i : ℕ) : DecidableRel (diffGraph n i).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ = i))

theorem diff_distance {x y : Finset (Fin n)} (hi : 0 < i) :
    (diffGraph n i).Adj x y ↔ #(x ∆ y) = i := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h
  omega

theorem diff_zero (n : ℕ) : diffGraph n 0 = ⊥ := by
  ext x y
  change x ≠ y ∧ #(x ∆ y) = 0 ↔ False
  simp [← bot_eq_empty, symmDiff_eq_bot]

theorem diff_card (x y : Finset (Fin n)) :
    #(x ∆ y) + 2 * #(x ∩ y) = #x + #y := by
  have h : x ∩ y ⊆ x ∪ y := (inter_subset_left ..).trans subset_union_left
  rw [symmDiff_eq_sup_sdiff_inf, sup_eq_union, inf_eq_inter, card_sdiff_of_subset h]
  have := card_le_card h
  have := card_inter_add_card_union x y
  omega

theorem diff_parity {x y : Finset (Fin n)} (a : (diffGraph n i).Adj x y) :
    #x % 2 = #y % 2 ↔ i % 2 = 0 := by
  have := diff_card x y
  rw [a.2] at this
  omega

def uniformDiff (n k i : ℕ) : SimpleGraph (KSets n k) :=
  (diffGraph n i).comap Subtype.val

theorem uniform_johnson (n k i : ℕ) :
    uniformDiff n k (2 * k - 2 * i) = johnson n k i := by
  ext x y
  change (x.val ≠ y.val ∧ #(x.val ∆ y.val) = 2 * k - 2 * i) ↔
    x ≠ y ∧ #(x.val ∩ y.val) = i
  have h := diff_card x.val y.val
  rw [x.property, y.property] at h
  rw [Ne, Subtype.val_inj]
  refine and_congr_right fun hn => ?_
  have hp : 0 < #(x.val ∆ y.val) := by
    by_contra! he
    apply hn
    exact Subtype.ext (symmDiff_eq_bot.mp (card_eq_zero.mp (by omega)))
  omega

def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := #{j | x j ≠ y j} = 1
  symm := by intro x y h; simpa only [ne_comm (a := y _) (b := x _)] using h
  loopless := ⟨by intro x; simp⟩

instance (n : ℕ) : DecidableRel (cube n).Adj := fun x y =>
  inferInstanceAs (Decidable (#{j | x j ≠ y j} = 1))

def bits (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun s j := decide (j ∈ s)
  invFun x := univ.filter fun j => x j
  left_inv := by intro s; ext j; simp
  right_inv := by intro x; funext j; simp

def cubeIso (n : ℕ) : diffGraph n 1 ≃g cube n where
  toEquiv := bits n
  map_rel_iff' := by
    intro x y
    change #{j | bits n x j ≠ bits n y j} = 1 ↔ (diffGraph n 1).Adj x y
    rw [diff_distance (by decide)]
    have char : univ.filter (fun j => bits n x j ≠ bits n y j) = x ∆ y := by
      ext j
      by_cases hx : j ∈ x <;> by_cases hy : j ∈ y <;> simp [bits, hx, hy, mem_symmDiff]
    rw [char]

theorem cube_iso (n : ℕ) : Nonempty (diffGraph n 1 ≃g cube n) := ⟨cubeIso n⟩

theorem diff_degree (x : Finset (Fin n)) : (diffGraph n 1).degree x = n := by
  have h : (diffGraph n 1).neighborFinset x = univ.image (fun j => x ∆ {j}) := by
    ext y
    rw [mem_neighborFinset, diff_distance (by decide), card_eq_one, mem_image]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, mem_univ _, by rw [← hj, symmDiff_symmDiff_cancel_left]⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨j, symmDiff_symmDiff_cancel_left _ _⟩
  have inj : Function.Injective (fun j : Fin n => x ∆ {j}) := by
    intro a b h
    simpa using congrArg (fun y => x ∆ y) h
  rw [← card_neighborFinset_eq_degree, h, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem cube_regular (n : ℕ) : (cube n).IsRegularOfDegree n := by
  intro x
  obtain ⟨y, rfl⟩ := (cubeIso n).surjective x
  exact ((cubeIso n).degree_eq y).trans (diff_degree y)

theorem cube_order (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

def weight (x : Fin n → Bool) := #((bits n).symm x)

def evenWords (n : ℕ) := univ.filter (fun x : Fin n → Bool => weight x % 2 = 0)

def oddWords (n : ℕ) := univ.filter (fun x : Fin n → Bool => ¬ weight x % 2 = 0)

theorem cube_bipartite (n : ℕ) : (cube n).IsBipartiteWith (evenWords n) (oddWords n) := by
  constructor
  · refine Set.disjoint_left.mpr ?_
    intro x h h'
    simp [evenWords] at h
    simp [oddWords, h] at h'
  intro x y h
  have a := (cubeIso n).symm.map_adj_iff.mpr h
  have p : weight x % 2 = weight y % 2 ↔ 1 % 2 = 0 := diff_parity a
  simp only [evenWords, oddWords, mem_coe, mem_filter, mem_univ, true_and]
  omega

theorem cube_parts (hn : 0 < n) :
    #(evenWords n) = 2 ^ (n - 1) ∧ #(oddWords n) = 2 ^ (n - 1) ∧
    #(cube n).edgeFinset = n * 2 ^ (n - 1) := by
  have h := cube_bipartite n
  have a := isBipartiteWith_sum_degrees_eq_card_edges h
  have b := isBipartiteWith_sum_degrees_eq_card_edges' h
  simp only [(cube_regular n).degree_eq, sum_const, smul_eq_mul] at a b
  have eql := Nat.eq_of_mul_eq_mul_right hn (a.trans b.symm)
  have total : #(evenWords n) + #(oddWords n) = 2 ^ n :=
    (card_filter_add_card_filter_not _).trans (card_univ.trans (cube_order n))
  have pw : 2 ^ n = 2 ^ (n-1) * 2 :=
    calc
      _ = 2 ^ (n-1+1) := by rw [Nat.sub_add_cancel hn]
      _ = _ := pow_succ ..
  have size : #(evenWords n) = 2 ^ (n - 1) := by omega
  exact ⟨size, eql.symm.trans size, by rw [← a, size, mul_comm]⟩

theorem odd_flip_distance {x y : Finset (Fin n)} :
    #(xᶜ ∆ y) = n - #(x ∆ y) := by
  have e : xᶜ ∆ y = (x ∆ y)ᶜ := by
    ext j
    simp only [mem_symmDiff, mem_compl]
    tauto
  rw [e, card_compl, Fintype.card_fin]

def flipOdd (x : Finset (Fin n)) := if #x % 2 = 0 then x else xᶜ

theorem flip_twice (hn : n % 2 = 0) (x : Finset (Fin n)) : flipOdd (flipOdd x) = x := by
  by_cases he : #x % 2 = 0
  · simp [flipOdd, he]
  · have le := card_le_univ x
    rw [Fintype.card_fin] at le
    have hc : #xᶜ % 2 ≠ 0 := by rw [card_compl, Fintype.card_fin]; omega
    simp [flipOdd, he, hc]

theorem flip_adj (hi : i % 2 = 1) (hlt : i < n) {x y : Finset (Fin n)}
    (h : (diffGraph n i).Adj x y) : (diffGraph n (n-i)).Adj (flipOdd x) (flipOdd y) := by
  have p := diff_parity h
  rw [diff_distance (by omega)]
  by_cases he : #x % 2 = 0
  · have ho : #y % 2 ≠ 0 := by omega
    rw [flipOdd, if_pos he, flipOdd, if_neg ho, symmDiff_comm, odd_flip_distance,
      symmDiff_comm, h.2]
  · have ho : #y % 2 = 0 := by omega
    rw [flipOdd, if_neg he, flipOdd, if_pos ho, odd_flip_distance, h.2]

theorem diff_flip_iso (hn : n % 2 = 0) (hi : i % 2 = 1) (hle : i ≤ n) :
    Nonempty (diffGraph n i ≃g diffGraph n (n-i)) := by
  refine ⟨⟨⟨flipOdd, flipOdd, flip_twice hn, flip_twice hn⟩, ?_⟩⟩
  intro x y
  change (diffGraph n (n-i)).Adj (flipOdd x) (flipOdd y) ↔ (diffGraph n i).Adj x y
  refine ⟨fun h => ?_, flip_adj hi (by omega)⟩
  have a := flip_adj (i := n - i) (by omega) (by omega) h
  rwa [flip_twice hn, flip_twice hn, Nat.sub_sub_self hle] at a

theorem cube_distance (x y : Fin n → Bool) :
    (cube n).Adj x y ↔ (∑ j, Nat.dist (x j).toNat (y j).toNat) = 1 := by
  change #{j | x j ≠ y j} = 1 ↔ _
  rw [card_filter]
  have same : (∑ j, if x j ≠ y j then 1 else 0) =
      ∑ j, Nat.dist (x j).toNat (y j).toNat := by
    apply sum_congr rfl
    intro j _
    cases x j <;> cases y j <;> decide
  rw [same]

end Xu
