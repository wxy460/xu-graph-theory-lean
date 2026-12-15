import XuGraph.Chapter04.TileTemplate

namespace Xu.Tiling.Packed

variable {a b c i j m : ℕ}

def slot (x i : ℕ) : ℕ := x / 65536 ^ i % 65536

def spread (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => x + 65536 * spread x k

def high (m : ℕ) := spread 32768 m

def low (m : ℕ) := high m - spread 1 m

theorem slot_lt (x i : ℕ) : slot x i < 65536 := Nat.mod_lt _ (by decide)

@[simp] theorem slot_zero : slot 0 i = 0 := by simp [slot]

theorem slot_one (x : ℕ) : slot x 0 = x % 65536 := by simp [slot]

theorem slot_next (x i : ℕ) : slot x (i+1) = slot (x / 65536) i := by
  simp only [slot,pow_succ',Nat.div_div_eq_div_mul]

theorem slot_spread (s : a < 65536) (h : i < m) : slot (spread a m) i = a := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => rw [slot_one,spread,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s]
    | succ i =>
      rw [slot_next,spread,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt s,zero_add]
      exact ih (by omega)

theorem slot_high (h : i < m) : slot (high m) i = 32768 :=
  slot_spread (by decide) h

theorem slot_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  unfold slot
  rw [show 65536 = 2^16 from rfl,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem slot_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  unfold slot
  rw [show 65536 = 2^16 from rfl,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem slot_xor (x y i : ℕ) : slot (x ^^^ y) i = slot x i ^^^ slot y i := by
  unfold slot
  rw [show 65536 = 2^16 from rfl,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem add_div (ok : ∀ j < i, slot a j + slot b j < 65536) :
    (a+b) / 65536^i = a / 65536^i + b / 65536^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ok i (by omega)
    unfold slot at h
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ih (fun j hj => ok j (by omega))]
    omega

theorem sub_div (l : b ≤ a) (ok : ∀ j < i, slot b j ≤ slot a j) :
    (a-b) / 65536^i = a / 65536^i - b / 65536^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ok i (by omega)
    have e : b / 65536^i ≤ a / 65536^i := Nat.div_le_div_right l
    unfold slot at h
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ih (fun j hj => ok j (by omega))]
    omega

theorem slot_add (ok : ∀ j ≤ i, slot a j + slot b j < 65536) :
    slot (a+b) i = slot a i + slot b i := by
  have h := ok i le_rfl
  unfold slot at h ⊢
  rw [add_div (fun j hj => ok j hj.le)]
  omega

theorem slot_sub (l : b ≤ a) (ok : ∀ j ≤ i, slot b j ≤ slot a j) :
    slot (a-b) i = slot a i - slot b i := by
  have h := ok i le_rfl
  have e : b / 65536^i ≤ a / 65536^i := Nat.div_le_div_right l
  unfold slot at h ⊢
  rw [sub_div l (fun j hj => ok j hj.le)]
  omega

theorem spread_le (l : a ≤ b) : spread a m ≤ spread b m := by
  induction m with
  | zero => simp [spread]
  | succ m ih => simp only [spread]; omega

theorem slot_low (h : i < m) : slot (low m) i = 32767 := by
  have h1 : spread 1 m ≤ high m := spread_le (by decide)
  rw [low,slot_sub h1,slot_high h,slot_spread (by decide) h]
  intro j hj
  rw [slot_spread (by decide) (hj.trans_lt h),slot_high (hj.trans_lt h)]
  decide

def Small (m x : ℕ) := ∀ j < m, slot x j < 32768

def fits (m x : ℕ) := (x &&& spread 16383 m) == x

theorem fits_bound (h : fits m a) (l : i < m) : slot a i < 16384 := by
  have e := congrArg (fun x => slot x i) (eq_of_beq h)
  change slot (a &&& spread 16383 m) i = slot a i at e
  rw [slot_and,slot_spread (by decide) l] at e
  exact Nat.lt_succ_of_le (e ▸ (Nat.and_le_right (n := slot a i) (m := 16383)) : slot a i ≤ 16383)

theorem small_of_fits (h : fits m a) : Small m a :=
  fun _ l => lt_trans (fits_bound h l) (by decide)

theorem small_zero : Small m 0 := by
  intro i _
  rw [slot_zero]
  decide

theorem add_fits (ha : fits m a) (hb : fits m b) (l : i < m) :
    slot (a+b) i = slot a i + slot b i := by
  refine slot_add fun j hj => ?_
  have := fits_bound ha (hj.trans_lt l)
  have := fits_bound hb (hj.trans_lt l)
  omega

theorem small_add (ha : fits m a) (hb : fits m b) : Small m (a+b) := by
  intro i l
  rw [add_fits ha hb l]
  have := fits_bound ha l
  have := fits_bound hb l
  omega

theorem slot_mask (h : Small m a) (l : i < m) : slot (a &&& low m) i = slot a i := by
  rw [slot_and,slot_low l]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 15) (h i l)

theorem high_bit (s : a < 65536) :
    a &&& 32768 = if 32768 ≤ a then 32768 else 0 := by
  have t : (a &&& 32768) % 32768 = 0 := by
    rw [show 32768 = 2^15 from rfl,Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
  have v : (a &&& 32768) / 32768 = a / 32768 &&& 1 := by
    rw [show 32768 = 2^15 from rfl,Nat.and_div_two_pow,Nat.div_self (by decide)]
  have f : a / 32768 = 0 ∨ a / 32768 = 1 := by omega
  rcases f with f|f <;> rw [f] at v <;> norm_num at v <;> split <;> omega

theorem slot_half (l : i < m) (x : ℕ) :
    slot ((x &&& high m) >>> 15) i = (slot x i &&& 32768) / 32768 := by
  rw [Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,slot_and]
  have formula (v : ℕ) : slot (v / 2 ^ 15) i % 2 = slot v i / 32768 := by
    unfold slot
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 65536),Nat.div_div_eq_div_mul,
      Nat.mul_comm (2^15),← Nat.div_div_eq_div_mul]
    exact (Nat.mod_mul_right_div_self _ 32768 2).symm
  have hh : high m / 2 ^ 15 = spread 1 m := by
    have : high m = 32768 * spread 1 m := by
      clear l
      unfold high
      induction m with
      | zero => rfl
      | succ z ih => rw [spread, spread,ih]; ring
    rw [this]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [hh,slot_spread (by decide) l,show 1 = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    show 2^1 = 2 from rfl,formula]
  have := slot_lt x i
  rw [high_bit this]
  split <;> omega

def fastSlot (x i : ℕ) := (x >>> (16 * i)) &&& 65535

theorem fastSlot_eq (x i : ℕ) : fastSlot x i = slot x i := by
  change ((x >>> (16*i)) &&& (2^16 - 1)) = slot x i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, slot]
  rfl

end Xu.Tiling.Packed
