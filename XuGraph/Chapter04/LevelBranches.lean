import XuGraph.Chapter04.LevelCurrent

namespace Xu.Tiling.LevelSearch.Quick
open Packed

variable {i j n c m k r h : ℕ} {a b t u : List Arc} {keep : Bands → Bool}

theorem read_in (e : Arc) (i : ℕ) :
    slot (incoming e) i = if e.2 = i then 1 else 0 := by
  simpa [incoming] using single (a := 1) (by decide) e.2 i

theorem check_in (l : t.length ≤ 15) (n i : ℕ) :
    fastSlot (make n t).degree i = (t.filter fun e => e.2 == i).length := by
  rw [fastSlot_eq]
  change slot (t.map incoming).sum i = _
  rw [(read_sum (k := 1) t incoming (by omega) (fun e _ j => by rw [read_in]; split <;> omega) i).1]
  clear l
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [List.map_cons,List.sum_cons,ih,read_in]
    by_cases h : e.2 = i <;> simp [h, Nat.add_comm]

theorem degree_parts (t : List Arc) (i : ℕ) :
    (t.filter fun e => decide (e.2 < i)).length + (t.filter fun e => e.2 == i).length =
      (t.filter fun e => decide (e.2 ≤ i)).length := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rcases lt_trichotomy e.2 i with h|h|h
    · simp [h,h.ne,h.le]; omega
    · simp [h]; omega
    · simp [h.not_ge,h.ne',show ¬e.2 < i from h.not_gt,ih]

theorem before_next (t : List Arc) (l : a ∈ (row n i).sublists) :
    ((t++a).filter fun e => decide (e.2 < i+1)).length =
      (t.filter fun e => decide (e.2 ≤ i)).length := by
  have d : (a.filter fun e => decide (e.2 < i+1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have w := row_mem.mp ((List.mem_sublists.mp l).subset he)
    simp only [decide_eq_true_eq]
    omega
  rw [List.filter_append,d,List.append_nil]
  simp only [Nat.lt_succ_iff]

theorem joined (t a : List Arc) (n : ℕ) :
    (make n t).join (make n a) = make n (t++a) := by
  simp [make,Board.join]

theorem bounded_attach (s : bounded n t) (l : a ∈ (row n i).sublists) :
    bounded n (t++a) := by
  intro e he
  rcases List.mem_append.mp he with u|u
  · exact s _ u
  have w := row_mem.mp ((List.mem_sublists.mp l).subset u)
  exact ⟨w.2.1.le.trans w.2.2,w.2.2⟩

theorem bounded_build (a : t ∈ build m n r i) : bounded n t := by
  induction i generalizing t with
  | zero =>
    simp only [build,List.mem_singleton] at a
    subst t
    simp [bounded]
  | succ i ih =>
    rw [build] at a
    obtain ⟨b,hb,c⟩ := List.mem_flatMap.mp a
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp c
    exact bounded_attach (ih hb) (List.mem_filter.mp hd).1

theorem step_choice (s : u ∈ choices m n r i t) :
    ∃ a ∈ (row n i).sublists, u = t++a := by
  simp only [choices] at s
  generalize (if i == 0 then r else max (3-(t.filter fun e => e.2 == i).length) 1) = v at s
  split at s
  · contradiction
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp s
    exact ⟨a,(List.mem_filter.mp ha).1,rfl⟩

theorem rows_valid (s : bounded n t) (w : u ∈ completeRows m n r i k t) :
    bounded n u ∧ u.length = m ∧ t.length ≤ m := by
  induction k generalizing i t with
  | zero =>
    rw [completeRows] at w
    split at w
    next a =>
      simp only [List.mem_singleton] at w
      subst u
      obtain q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).1
      exact ⟨s,q,q.le⟩
    next => contradiction
  | succ k ih =>
    rw [completeRows] at w
    obtain ⟨b,hb,c⟩ := List.mem_flatMap.mp w
    obtain ⟨a,d,h⟩ := step_choice hb
    subst b
    obtain ⟨p,q,y⟩ := ih (bounded_attach s d) c
    rw [List.length_append] at y
    exact ⟨p,q,by omega⟩

theorem reached (l : m ≤ 15) (s : bounded n t) (w : u ∈ completeRows m n r i k t) :
    make n u ∈ descend m n r i k (initial n i t).1 (make n t) := by
  induction k generalizing i t with
  | zero =>
    have len := (rows_valid s w).2.2.trans l
    rw [completeRows] at w
    rw [descend,check_in len]
    change make n u ∈ if t.length == m && decide (r ≤ (t.filter fun e => e.2 == n).length)
      then [make n t] else []
    split at w
    next a => rw [if_pos a,List.mem_singleton, List.mem_singleton.mp w]
    next => contradiction
  | succ k ih =>
    have len := (rows_valid s w).2.2.trans l
    rw [completeRows] at w
    obtain ⟨b,hb,c⟩ := List.mem_flatMap.mp w
    rw [descend, check_in len]
    simp only [initial, degree_parts]
    simp only [choices] at hb
    generalize (if i == 0 then r else max (3-(t.filter fun e => e.2 == i).length) 1) = v at hb ⊢
    split at hb
    next => contradiction
    next h =>
      rw [show (make n t).count = t.length from rfl,if_neg h,menu]
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
      refine List.mem_flatMap.mpr ⟨make n d,List.mem_map.mpr ⟨d,hd,rfl⟩,?_⟩
      rw [joined,← before_next t (List.mem_filter.mp hd).1]
      exact ih (bounded_attach s (List.mem_filter.mp hd).1) c

theorem has_run {bs : List Board} {q : Board} (a : tested keep n bs c) (b : q ∈ bs) :
    ∃ z, valid keep n q z := by
  induction bs generalizing c with
  | nil => contradiction
  | cons x t ih =>
    rw [tested,Bool.and_eq_true] at a
    rcases List.mem_cons.mp b with h|h
    · exact ⟨c,h.symm ▸ a.1⟩
    · exact ih a.2 h

theorem section_done (l : m ≤ 15) (a : tested keep n (collect m n r i j h) c)
    (z : solvedAfter keep m n r i (j+h)) : solvedAfter keep m n r i j := by
  intro b v t w
  rw [← List.take_append_drop h (sections m n r i j),List.mem_append] at v
  rcases v with v|v
  · have e := bounded_build (List.mem_of_mem_drop (List.mem_of_mem_take v))
    obtain ⟨s,q⟩ := has_run (q := make n t) a
      (List.mem_flatMap.mpr ⟨b,v,reached l e w⟩)
    obtain ⟨p,x,_⟩ := rows_valid e w
    exact ⟨_,correct p (x.le.trans l) q⟩
  unfold sections at v
  rw [List.drop_drop] at v
  exact z b v t w

end Xu.Tiling.LevelSearch.Quick
