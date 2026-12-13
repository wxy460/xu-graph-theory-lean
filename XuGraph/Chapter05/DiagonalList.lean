import XuGraph.Chapter05.KuhnMunkres
import Mathlib.Data.List.Permutation

namespace Xu.Assignment
open Finset

variable {n : ℕ} {w : Board n ℤ} {p : Fin n → Fin n} {l : List (Fin n)}

def decode (l : List (Fin n)) (i : Fin n) := l[i.val]?.getD i

def orders (n : ℕ) := (List.finRange n).permutations'.map decode

theorem decode_ofFn (p : Fin n → Fin n) : decode (List.ofFn p) = p := by
  funext i
  simp [decode,i.isLt]

theorem ofFn_decode (h : l.length = n) : List.ofFn (decode l) = l := by
  apply List.ext_getElem (by simp [h])
  intro i _ k
  simp [decode,k]

theorem mem_orders : p ∈ orders n ↔ IsDiagonal p := by
  rw [orders,List.mem_map]
  constructor
  · rintro ⟨a,h,rfl⟩
    have t := List.mem_permutations'.mp h
    have s : a.length = n := by simpa using t.length_eq
    rw [IsDiagonal,← Finite.injective_iff_bijective,← List.nodup_ofFn,ofFn_decode s]
    exact t.nodup_iff.mpr (List.nodup_finRange _)
  intro h
  refine ⟨_,List.mem_permutations'.mpr ?_,decode_ofFn p⟩
  rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr h.1) (List.nodup_finRange _)]
  intro i
  simp [h.2 i]

theorem unique_orders (n : ℕ) : (orders n).Nodup := by
  refine List.Nodup.map_on ?_ ((List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_finRange _)))
  intro l a r b h
  have x := ofFn_decode (l := l) (by simpa using (List.mem_permutations'.mp a).length_eq)
  have y := ofFn_decode (l := r) (by simpa using (List.mem_permutations'.mp b).length_eq)
  rw [← x,← y,h]

def score (w : Board n ℤ) (p : Fin n → Fin n) := ∑ i, w i (p i)

def byValue (w : Board n ℤ) (k : ℤ) := (orders n).filter (fun p => decide (score w p = k))

theorem score_count (w : Board n ℤ) (k : ℤ) :
    {p | IsDiagonal p ∧ score w p = k}.ncard = (byValue w k).length := by
  classical
  have h : {p | IsDiagonal p ∧ score w p = k} = (↑(byValue w k).toFinset : Set _) := by
    ext
    simp [byValue,mem_orders]
  rw [h,Set.ncard_coe_finset,byValue,List.toFinset_card_of_nodup ((unique_orders n).filter _)]

def scanBudget (n checks : ℕ) :=
  n*n + n + checks * (4*(n*n)+2*n+1)

theorem polynomial {W : Type*} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    [NeZero n] (w : Board n W) : scanBudget n (kuhnMunkres w).checks ≤ 23*n^4 := by
  have z := NeZero.pos n
  have h : n ≤ n*n := Nat.le_mul_of_pos_left n z
  have g : 1 ≤ n*n := le_trans z h
  have a : (kuhnMunkres w).checks ≤ 3*n^2 := by
    have t := (correct w).2.2.2
    nlinarith
  have b : 4*(n*n)+2*n+1 ≤ 7*n^2 := by nlinarith
  have d : n*n ≤ n^4 := by
    simpa [pow_two] using Nat.pow_le_pow_right z (show 2 ≤ 4 by decide)
  unfold scanBudget
  nlinarith [Nat.mul_le_mul a b]

end Xu.Assignment
