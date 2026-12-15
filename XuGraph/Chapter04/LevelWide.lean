import XuGraph.Chapter04.LevelProject

namespace Xu.Tiling.LevelSearch.Reduced.Wide

variable {a b c i j m : ℕ}

def slot (x i : ℕ) : ℕ := x / 4194304 ^ i % 4194304

def spread (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => x + 4194304 * spread x k

theorem slot_lt (x i : ℕ) : slot x i < 4194304 := Nat.mod_lt _ (by decide)

@[simp] theorem slot_zero : slot 0 i = 0 := by simp [slot]

theorem slot_one (x : ℕ) : slot x 0 = x % 4194304 := by simp [slot]

theorem slot_next (x i : ℕ) : slot x (i+1) = slot (x / 4194304) i := by
  simp only [slot,pow_succ',Nat.div_div_eq_div_mul]

theorem slot_spread (s : a < 4194304) (h : i < m) : slot (spread a m) i = a := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => rw [slot_one,spread,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s]
    | succ i =>
      rw [slot_next,spread,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt s,zero_add]
      exact ih (by omega)

theorem slot_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  unfold slot
  rw [show 4194304 = 2^22 from rfl,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem slot_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  unfold slot
  rw [show 4194304 = 2^22 from rfl,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem add_div (ok : ∀ j < i, slot a j + slot b j < 4194304) :
    (a+b) / 4194304^i = a / 4194304^i + b / 4194304^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ok i (by omega)
    unfold slot at h
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ih (fun j hj => ok j (by omega))]
    omega

theorem slot_add (ok : ∀ j ≤ i, slot a j + slot b j < 4194304) :
    slot (a+b) i = slot a i + slot b i := by
  have h := ok i le_rfl
  unfold slot at h ⊢
  rw [add_div (fun j hj => ok j hj.le)]
  omega

def fastSlot (x i : ℕ) := (x >>> (22 * i)) &&& 4194303

theorem fastSlot_eq (x i : ℕ) : fastSlot x i = slot x i := by
  change ((x >>> (22*i)) &&& (2^22 - 1)) = slot x i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, slot]
  rfl

def pos (n i j : ℕ) := 4194304^((2*n+1)*i + (n-j))

def flow (cross : Bool) (n : ℕ) (e : Arc) :=
  if cross then pos n e.1 e.2 + pos n e.2 e.1 else pos n e.1 e.1 + pos n e.2 e.2

def mask (n : ℕ) := (List.range' 2 (n-1)).foldr
  (fun i a => (4194303*pos n i 0) ||| a) 0

def clean (n c : ℕ) := c &&& spread 65535 (n+1)

def values (n z : ℕ) := (List.range (n+1)).map fun i => (fastSlot z i : ℤ)

variable {k n : ℕ}

theorem offset (a b i : ℕ) : slot (4194304^b*a) i = if i < b then 0 else slot a (i-b) := by
  induction b generalizing i with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Nat.mul_assoc]
    cases i with
    | zero => simp [slot_one]
    | succ i =>
      rw [slot_next, Nat.mul_div_cancel_left _ (by decide), ih]
      simp

theorem single (ha : a < 4194304) (b i : ℕ) :
    slot (4194304^b*a) i = if b = i then a else 0 := by
  rw [offset]
  rcases lt_trichotomy b i with h|h|h
  · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show i-b ≠ 0 by omega)
    rw [if_neg (by omega),if_neg (by omega),hr,slot_next,Nat.div_eq_of_lt ha,slot_zero]
  · simp [h,slot_one,Nat.mod_eq_of_lt ha]
  · rw [if_pos h,if_neg (by omega)]

theorem past (s : a < 4194304) (h : b ≤ i) : slot (spread a b) i = 0 := by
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

theorem clean_le (n c i : ℕ) : slot (clean n c) i ≤ 65535 := by
  by_cases p : i < n+1
  · rw [clean,slot_and,slot_spread (by decide) p]
    exact Nat.and_le_right
  · rw [clean_past (by omega)]
    omega

theorem read_sum {α : Type} (t : List α) (f : α → ℕ) (h : t.length*k < 4194304)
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

theorem pos_le (n u v c i : ℕ) : slot (pos n u v*clean n c) i ≤ 65535 := by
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
    slot (flow p n e*clean n c) i ≤ 131070 := by
  cases p <;> simp only [flow,Bool.false_eq_true,↓reduceIte,read_pair]
  all_goals exact Nat.add_le_add (pos_le _ _ _ _ _) (pos_le _ _ _ _ _)

end Xu.Tiling.LevelSearch.Reduced.Wide
