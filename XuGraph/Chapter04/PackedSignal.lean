import XuGraph.Chapter04.PackedDigit

namespace Xu.Tiling.Packed

variable {m i a b : ℕ} {P Q : Prop}

open scoped Classical

def Signal (i x : ℕ) (P : Prop) := slot x i = if P then 32768 else 0

theorem Signal.and (h : Signal i a P) (k : Signal i b Q) : Signal i (a &&& b) (P ∧ Q) := by
  unfold Signal at *
  rw [slot_and,h,k]
  by_cases p : P <;> by_cases q : Q <;> simp [p,q]

theorem Signal.or (h : Signal i a P) (k : Signal i b Q) : Signal i (a ||| b) (P ∨ Q) := by
  unfold Signal at *
  rw [slot_or,h,k]
  by_cases p : P <;> by_cases q : Q <;> simp [p,q]

theorem Signal.neg (h : Signal i a P) (l : i < m) : Signal i (a ^^^ high m) (¬P) := by
  unfold Signal at *
  rw [slot_xor,h,slot_high l]
  by_cases p : P <;> simp [p]

theorem Signal.holds (h : Signal i a P) (l : i < m) (e : a = high m) : P := by
  by_contra v
  simp [Signal,v,e,slot_high l] at h

theorem Signal.absent (h : Signal i a P) (e : a = 0) : ¬P := by
  intro v
  simp [Signal,v,e] at h

theorem Signal.congr (h : Signal i a P) (e : P ↔ Q) : Signal i a Q := by
  rw [← e]
  exact h

def leq (m a b : ℕ) := (high m + b - (a &&& low m)) &&& high m
def eqv (m a b : ℕ) := (high m - ((a ^^^ b) &&& low m)) &&& high m

theorem leq_correct (ha : Small m a) (hb : Small m b) (l : i < m) :
    Signal i (leq m a b) (slot a i ≤ slot b i) := by
  have v : a &&& low m ≤ high m := Nat.and_le_right.trans (Nat.sub_le _ _)
  have d : ∀ j < m, slot (high m + b) j = 32768 + slot b j := by
    intro j u
    rw [slot_add,slot_high u]
    intro k hk
    rw [slot_high (hk.trans_lt u)]
    have := hb k (hk.trans_lt u)
    omega
  unfold Signal leq
  rw [slot_and,slot_high l,high_bit (slot_lt _ _),slot_sub (v.trans (Nat.le_add_right _ _)),
    slot_mask ha l,d i l]
  · split_ifs <;> omega
  intro j hj
  rw [slot_mask ha (hj.trans_lt l),d j (hj.trans_lt l)]
  have := ha j (hj.trans_lt l)
  omega

theorem eqv_correct (ha : Small m a) (hb : Small m b) (l : i < m) :
    Signal i (eqv m a b) (slot a i = slot b i) := by
  have v : (a ^^^ b) &&& low m ≤ high m := Nat.and_le_right.trans (Nat.sub_le _ _)
  have d : Small m (a ^^^ b) := by
    intro j u
    rw [slot_xor]
    exact Nat.xor_lt_two_pow (n := 15) (ha j u) (hb j u)
  unfold Signal eqv
  rw [slot_and,slot_high l,high_bit (slot_lt _ _),slot_sub v,slot_mask d l,slot_high l,slot_xor]
  · have eq : slot a i ^^^ slot b i = 0 ↔ slot a i = slot b i := by
      constructor
      · intro e
        have e' := congrArg (fun x => x ^^^ slot b i) e
        simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using e'
      · intro e
        rw [e,Nat.xor_self]
    split_ifs <;> omega
  intro j hj
  rw [slot_mask d (hj.trans_lt l),slot_high (hj.trans_lt l)]
  exact (d j (hj.trans_lt l)).le

def existsOn (T : List Piece) (p : Piece → ℕ) :=
  T.foldr (fun t b => p t ||| b) 0

theorem exists_correct {T : List Piece} {v : Piece → ℕ} {p : Piece → Prop}
    (h : ∀ t ∈ T, Signal i (v t) (p t)) : Signal i (existsOn T v) (∃ t ∈ T, p t) := by
  induction T with
  | nil => simp [Signal,existsOn]
  | cons a T ih =>
    apply ((h a (by simp)).or (ih fun u hu => h u (by simp [hu]))).congr
    simp

end Xu.Tiling.Packed
