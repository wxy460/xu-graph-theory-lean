import XuGraph.Chapter04.LevelRows

namespace Xu.Tiling.LevelSearch.Reduced.Wide


variable {i j n c : ℕ} {t : List Arc} {keep : Bands → Bool}

def clash (n : ℕ) (t : List Arc) (z : List ℤ) (i j : ℕ) : Bool :=
  if decide (j < 16) then
    i != j && decide (i ≤ n ∧ j ≤ n) && height z i == height z j
  else
    match t[i-16]?,t[j-16]? with
    | some e,some f => e != f && lengthAt z e == lengthAt z f
    | _,_ => false

theorem clear_clash (z : List ℤ) (s : Suitable n t z) (i j : ℕ) :
    clash n t z i j = false := by
  unfold clash
  split
  · by_contra! w
    simp only [Bool.not_eq_false,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at w
    exact w.1.1 (s.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le w.1.2.1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le w.1.2.2)) w.2)
  split
  · rename_i e f a b
    by_contra! w
    simp only [Bool.not_eq_false,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at w
    exact w.1 (s.2 (List.mem_toFinset.mpr (List.mem_of_getElem? a))
      (List.mem_toFinset.mpr (List.mem_of_getElem? b)) w.2)
  rfl

def frame (n : ℕ) (t : List Arc) (v : ℕ) : Bands :=
  ⟨(fastSlot (product n t true v) (center n 0) : ℤ) -
     fastSlot (product n t false v) (center n 0),fastSlot v 1,
     t.map (dataAt (values n v))⟩

theorem frame_eq (a : 0 < n) (h : bounded n t) (l : t.length ≤ 31) (c : ℕ) :
    frame n t (clean n c) = record t (values n (clean n c)) := by
  rw [frame,record,net h l,get_value _ a]

def inspect (keep : Bands → Bool) (n : ℕ) (t : List Arc) (c : ℕ) :=
  let v := clean n c
  fastSlot v 0 == 0 && fastSlot v 1 != 0 && balanced n t v &&
    (keep (frame n t v) ||
      clash n t (values n v) ((c >>> 16) &&& 63) ((c >>> 38) &&& 63))

theorem inspect_valid (a : 0 < n) (h : bounded n t) (l : t.length ≤ 31)
    (v : inspect keep n t c) : Valid keep n t (values n (clean n c)) := by
  simp only [inspect,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.or_eq_true] at v
  obtain ⟨⟨⟨e,d⟩,b⟩,w⟩ := v
  refine ⟨?_,?_,fun _ r s => zero h l b r s,?_⟩
  · rw [get_value _ (Nat.zero_le n),e];rfl
  · rw [get_value _ a]
    exact_mod_cast Nat.pos_of_ne_zero d
  intro s
  rw [frame_eq a h l,clear_clash _ s] at w
  exact w.resolve_right (by decide)

def batch (keep : Bands → Bool) (n : ℕ) : List (List Arc) → ℕ → ℕ → Bool
  | [],c,d => c == 0 && d == 0
  | _::_,_,0 => false
  | t::l,c,d+1 => inspect keep n t c && batch keep n l (c >>> (22*(n+1))) d

def Accepted (keep : Bands → Bool) (n : ℕ) (gs : List (List Arc)) :=
  ∀ t ∈ gs, t.length ≤ 31 → bounded n t → ∃ z, Valid keep n t z

theorem batch_valid {l : List (List Arc)} {d : ℕ} (a : 0 < n) (v : batch keep n l c d) :
    Accepted keep n l ∧ l.length = d := by
  induction l generalizing c d with
  | nil =>
    rw [batch,Bool.and_eq_true,beq_iff_eq (a := d)] at v
    exact ⟨by simp [Accepted],v.2.symm⟩
  | cons t l ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [batch,Bool.and_eq_true] at v
      obtain ⟨s,w⟩ := ih v.2
      refine ⟨?_,by rw [List.length_cons,w]⟩
      intro u m y b
      rcases List.mem_cons.mp m with rfl | k
      · exact ⟨_,inspect_valid a b y v.1⟩
      exact s u k y b

end Xu.Tiling.LevelSearch.Reduced.Wide
