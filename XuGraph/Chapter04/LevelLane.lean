import XuGraph.Chapter04.LevelFast

namespace Xu.Tiling.LevelSearch.Quick
open Packed

variable {a b i j k n c : ℕ}

theorem offset (a b i : ℕ) : slot (65536^b*a) i = if i < b then 0 else slot a (i-b) := by
  induction b generalizing i with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Nat.mul_assoc]
    cases i with
    | zero => simp [slot_one]
    | succ i =>
      rw [slot_next, Nat.mul_div_cancel_left _ (by decide), ih]
      simp

theorem single (ha : a < 65536) (b i : ℕ) :
    slot (65536^b*a) i = if b = i then a else 0 := by
  rw [offset]
  rcases lt_trichotomy b i with h|h|h
  · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show i-b ≠ 0 by omega)
    rw [if_neg (by omega),if_neg (by omega),hr,slot_next,Nat.div_eq_of_lt ha,slot_zero]
  · simp [h,slot_one,Nat.mod_eq_of_lt ha]
  · rw [if_pos h,if_neg (by omega)]

theorem past (s : a < 65536) (h : b ≤ i) : slot (spread a b) i = 0 := by
  induction b generalizing i with
  | zero => simp [spread]
  | succ b ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [slot_next,spread,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt s,zero_add]
      exact ih (by omega)

theorem clean_past (h : n < i) : slot (clean n c) i = 0 := by
  rw [clean,slot_and,past (by decide) h,Nat.and_zero]

theorem clean_le (n c i : ℕ) : slot (clean n c) i ≤ 2047 := by
  by_cases p : i < n+1
  · rw [clean,slot_and,slot_spread (by decide) p]
    exact Nat.and_le_right
  · rw [clean_past (by omega)]
    omega

theorem read_sum {α : Type} (t : List α) (f : α → ℕ) (h : t.length*k < 65536)
    (s : ∀ x ∈ t, ∀ j, slot (f x) j ≤ k) (i : ℕ) :
    slot (t.map f).sum i = (t.map fun x => slot (f x) i).sum ∧
      slot (t.map f).sum i ≤ t.length*k := by
  induction t generalizing i with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, Nat.add_mul,one_mul] at h ⊢
    have z := ih (by omega) (fun y hy => s y (List.mem_cons_of_mem _ hy))
    have q (j : ℕ) : slot (f x) j + slot (t.map f).sum j ≤ t.length*k+k := by
      have := (z j).2
      have := s x (by simp) j
      omega
    simp only [List.map_cons,List.sum_cons,slot_add (fun j _ => (q j).trans_lt h)]
    exact ⟨congrArg (_ + ·) (z i).1,q i⟩

def center (n i : ℕ) := (2*n+1)*i+n

theorem read_pos (u v : ℕ) (hv : v ≤ n) (i : ℕ) :
    slot (pos n u v*clean n c) (center n i) = if u = i then slot (clean n c) v else 0 := by
  rw [pos,center,offset]
  rcases lt_trichotomy u i with h|h|h
  · have := Nat.mul_le_mul_left (2*n+1) (show u+1 ≤ i by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    rw [if_neg (by omega),if_neg (by omega),clean_past (by omega)]
  · subst u
    rw [if_neg (by omega),if_pos rfl]
    congr 1
    omega
  · have := Nat.mul_le_mul_left (2*n+1) (show i+1 ≤ u by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    rw [if_pos (by omega),if_neg (by omega)]

theorem pos_le (n u v c i : ℕ) : slot (pos n u v*clean n c) i ≤ 2047 := by
  rw [pos,offset]
  split
  · omega
  · exact clean_le _ _ _

theorem read_pair (n a b d e c i : ℕ) :
    slot ((pos n a b+pos n d e)*clean n c) i =
    slot (pos n a b*clean n c) i + slot (pos n d e*clean n c) i := by
  rw [Nat.add_mul]
  apply slot_add
  intro j _
  have := pos_le n a b c j
  have := pos_le n d e c j
  omega

theorem flow_le (p : Bool) (n : ℕ) (e : Arc) (c i : ℕ) :
    slot (flow p n e*clean n c) i ≤ 4094 := by
  cases p <;> simp only [flow,Bool.false_eq_true,↓reduceIte,read_pair]
  all_goals exact Nat.add_le_add (pos_le _ _ _ _ _) (pos_le _ _ _ _ _)

end Xu.Tiling.LevelSearch.Quick
