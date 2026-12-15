import XuGraph.Chapter04.PackedTest

namespace Xu.Tiling.Packed

open Finset
variable {m n k i w x y a b v : ℕ} {p : Piece} {T : List Piece}

def mark (x y a b : ℕ) : ℕ := if a = x ∧ b = y then 1 else 0

theorem hit_correct (xa : Small m x) (ya : Small m y) (sa : Small m a) (sb : Small m b)
    (l : i < m) : slot (hit m x y a b) i = mark (slot x i) (slot y i) (slot a i) (slot b i) := by
  have h := (eqv_correct sa xa l).and (eqv_correct sb ya l)
  unfold Signal at h
  rw [hit,slot_half l,h,mark]
  split_ifs <;> rfl

def Bounded (m v k : ℕ) := ∀ j < m, slot v j ≤ k

theorem Bounded.add {p q r s : ℕ} (h : Bounded m p r) (g : Bounded m q s)
    (t : r+s < 65536) (l : i < m) : slot (p+q) i = slot p i + slot q i :=
  slot_add fun _ u => lt_of_le_of_lt
    (Nat.add_le_add (h _ (u.trans_lt l)) (g _ (u.trans_lt l))) t

theorem Bounded.plus {p q r s : ℕ} (h : Bounded m p r) (g : Bounded m q s)
    (t : r+s < 65536) : Bounded m (p+q) (r+s) := by
  intro j l
  rw [h.add g t l]
  exact Nat.add_le_add (h j l) (g j l)

theorem hit_bounded (xa : Small m x) (ya : Small m y) (sa : Small m a) (sb : Small m b) :
    Bounded m (hit m x y a b) 1 := by
  intro i l
  rw [hit_correct xa ya sa sb l]
  unfold mark
  split <;> omega

theorem tally_bound (len : T.length ≤ 100) (xa : Small m x) (ya : Small m y)
    {f g : Piece → ℕ} (F : ∀ t ∈ T, Small m (f t)) (G : ∀ t ∈ T, Small m (g t)) :
    Bounded m (tally T m x y f g) T.length := by
  induction T with
  | nil => intro i _; simp [tally]
  | cons a T ih =>
    simp only [List.length_cons] at len
    have r := ih (by omega) (fun t ht => F t (by simp [ht])) (fun t ht => G t (by simp [ht]))
    have d := hit_bounded xa ya (F a (by simp)) (G a (by simp))
    rw [List.length_cons,Nat.add_comm]
    exact d.plus r (by omega)

theorem tally_map (len : T.length ≤ 100) (xa : Small m x) (ya : Small m y)
    {f g : Piece → ℕ} (F : ∀ t ∈ T, Small m (f t)) (G : ∀ t ∈ T, Small m (g t)) (l : i < m) :
    slot (tally T m x y f g) i = (T.map fun a =>
      mark (slot x i) (slot y i) (slot (f a) i) (slot (g a) i)).sum := by
  induction T with
  | nil => simp [tally]
  | cons a T ih =>
    simp only [List.length_cons] at len
    have h := F a (by simp)
    have g₀ := G a (by simp)
    have F' : ∀ t ∈ T, Small m (f t) := fun t ht => F t (by simp [ht])
    have G' : ∀ t ∈ T, Small m (g t) := fun t ht => G t (by simp [ht])
    have d := hit_bounded xa ya h g₀
    have r := tally_bound (by omega : T.length ≤ 100) xa ya F' G'
    change slot (hit m x y (f a) (g a) + tally T m x y f g) i = _
    rw [d.add r (by omega) l,hit_correct xa ya h g₀ l,ih (by omega) F' G',List.map_cons,List.sum_cons]

theorem slot_total {a b c d : ℕ} (p : Bounded m a n) (q : Bounded m b n)
    (r : Bounded m c 1) (s : Bounded m d 1) (l : i < m) (t : n ≤ 100) :
    slot (a+b+c+d) i = slot a i + slot b i + slot c i + slot d i := by
  have t₁ := p.plus q (by omega)
  have t₂ := t₁.plus r (by omega)
  rw [t₂.add s (by omega) l,t₁.add r (by omega) l,p.add q (by omega) l]

def read (i : ℕ) (p : Piece) : Piece := ⟨slot p.x i,slot p.y i,slot p.s i⟩

structure Fit (m : ℕ) (p : Piece) : Prop where
  fx : fits m p.x
  fy : fits m p.y
  fs : fits m p.s

theorem Fit.sx (h : Fit m p) : Small m p.x := small_of_fits h.fx
theorem Fit.sy (h : Fit m p) : Small m p.y := small_of_fits h.fy
theorem Fit.sr (h : Fit m p) : Small m p.r := small_add h.fx h.fs
theorem Fit.sb (h : Fit m p) : Small m p.b := small_add h.fy h.fs
theorem Fit.ss (h : Fit m p) : Small m p.s := small_of_fits h.fs

theorem Fit.right (h : Fit m p) (l : i < m) : slot p.r i = (read i p).r :=
  add_fits h.fx h.fs l

theorem Fit.bottom (h : Fit m p) (l : i < m) : slot p.b i = (read i p).b :=
  add_fits h.fy h.fs l

theorem tally_fin {F : Fin n → Piece} (len : n ≤ 100) (xa : Small m x) (ya : Small m y)
    {f g : Piece → ℕ} (a₁ : ∀ j, Small m (f (F j))) (a₂ : ∀ j, Small m (g (F j))) (l : i < m) :
    slot (tally (List.ofFn F) m x y f g) i =
      ∑ j, mark (slot x i) (slot y i) (slot (f (F j)) i) (slot (g (F j)) i) := by
  rw [tally_map (by simpa using len) xa ya _ _ l,List.map_ofFn,List.sum_ofFn]
  · rfl
  · simpa [List.mem_ofFn] using a₁
  · simpa [List.mem_ofFn] using a₂

theorem mark_delta (x y a b c d : ℕ) :
    delta a b x * delta c d y =
      (mark x y a c : ℤ) + mark x y b d - mark x y b c - mark x y a d := by
  have fact (u v : ℕ) : (mark x y u v : ℤ) =
      (if u = x then 1 else 0 : ℤ) * (if v = y then 1 else 0 : ℤ) := by
    unfold mark
    split_ifs <;> simp_all
  rw [delta,delta,fact,fact,fact,fact]
  ring

theorem testAt_correct {F : Fin n → Piece} (len : n ≤ 100) (wf : Small m w) (vf : Small m v)
    (pf : ∀ j, Fit m (F j)) (ha : Small m x) (hb : Small m y)
    (test : testAt m w v (List.ofFn F) x y) (l : i < m) :
    CheckAt (read i ∘ F) (slot w i) (slot v i) (slot x i) (slot y i) := by
  have fx := fun j => (pf j).sx
  have fy := fun j => (pf j).sy
  have fr := fun j => (pf j).sr
  have fb := fun j => (pf j).sb
  have t {f g : Piece → ℕ} (a' : ∀ j, Small m (f (F j))) (b' : ∀ j, Small m (g (F j))) :
      Bounded m (tally (List.ofFn F) m x y f g) (List.ofFn F).length :=
    tally_bound (by simpa using len) ha hb (by simpa [List.mem_ofFn] using a')
      (by simpa [List.mem_ofFn] using b')
  have h := congrArg (fun z => slot z i) (eq_of_beq test)
  have d : (List.ofFn F).length ≤ 100 := by simpa using len
  dsimp only at h
  rw [slot_total (t fx fy) (t fr fb) (hit_bounded ha hb small_zero vf)
      (hit_bounded ha hb wf small_zero) l d,
    slot_total (t fr fy) (t fx fb) (hit_bounded ha hb small_zero small_zero)
      (hit_bounded ha hb wf vf) l d,
    tally_fin len ha hb fx fy l, tally_fin len ha hb fr fb l, tally_fin len ha hb fr fy l,
    tally_fin len ha hb fx fb l, hit_correct ha hb small_zero vf l,
    hit_correct ha hb wf small_zero l, hit_correct ha hb small_zero small_zero l,
    hit_correct ha hb wf vf l,slot_zero] at h
  have e := congrArg (fun z : ℕ => (z : ℤ)) h
  simp only [Nat.cast_add,Nat.cast_sum,fun j => (pf j).right l,fun j => (pf j).bottom l] at e
  simp only [CheckAt,mark_delta,sum_sub_distrib,sum_add_distrib,Function.comp_apply]
  change ∑ j, (mark (slot x i) (slot y i) (slot (F j).x i) (slot (F j).y i) : ℤ) +
    ∑ j, (mark (slot x i) (slot y i) (read i (F j)).r (read i (F j)).b : ℤ) -
    ∑ j, (mark (slot x i) (slot y i) (read i (F j)).r (slot (F j).y i) : ℤ) -
    ∑ j, (mark (slot x i) (slot y i) (slot (F j).x i) (read i (F j)).b : ℤ) = _
  omega

end Xu.Tiling.Packed
