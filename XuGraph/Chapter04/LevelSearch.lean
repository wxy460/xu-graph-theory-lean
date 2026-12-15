import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Filter

namespace Xu.Tiling.LevelSearch
abbrev Arc := ℕ × ℕ

def row (n i : ℕ) : List Arc :=
  ((List.range (n+1)).filter (i < ·)).map (fun j => (i,j))

def accept (i : ℕ) (t b : List Arc) : Bool :=
  let l := (t.filter (fun e => e.2 == i)).length
  decide (t.length + b.length ≤ 8 ∧
    (i = 0 ∨ (0 < l ∧ 0 < b.length ∧ 3 ≤ l + b.length)))

def grow (n : ℕ) : ℕ → List (List Arc)
  | 0 => [[]]
  | i+1 => (grow n i).flatMap fun t =>
    ((row n i).sublists.filter (accept i t)).map (t ++ ·)

def casesAt (n : ℕ) := grow n n

set_option maxHeartbeats 3000000 in
theorem counts :
    (casesAt 2).length = 0 ∧ (casesAt 3).length = 2 ∧ (casesAt 4).length = 29 ∧
    (casesAt 5).length = 32 := by decide +kernel

open Finset
variable {n : ℕ} {A : Finset Arc}

structure Plausible (n : ℕ) (A : Finset Arc) (limit : ℕ := 8) : Prop where
  bound : A.card ≤ limit
  ordered : ∀ e ∈ A, e.1 < e.2 ∧ e.2 ≤ n
  internal : ∀ i, 0 < i → i < n →
    let l := (A.filter fun e => e.2 = i).card
    let m := (A.filter fun e => e.1 = i).card
    0 < l ∧ 0 < m ∧ 3 ≤ l + m

theorem row_mem {e : Arc} {i} :
    e ∈ row n i ↔ e.1 = i ∧ e.1 < e.2 ∧ e.2 ≤ n := by
  obtain ⟨u,v⟩ := e
  simp [row,Nat.lt_succ_iff]
  grind

theorem row_nodup (n i) : (row n i).Nodup :=
  List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_range.filter _)

theorem prefix_mem (h : Plausible n A) (i : ℕ) (k : i ≤ n) :
    ∃ t ∈ grow n i, t.Nodup ∧ t.toFinset = A.filter fun e => e.1 < i := by
  induction i with
  | zero => exact ⟨[],by simp [grow],by simp,by simp⟩
  | succ i ih =>
    obtain ⟨t,m,l,f⟩ := ih (by omega)
    let b := (row n i).filter (fun e => e ∈ A)
    have g : b.toFinset = A.filter (fun e => e.1 = i) := by
      ext e
      simp only [b,List.mem_toFinset,List.mem_filter,row_mem,decide_eq_true_eq,mem_filter]
      exact ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,h.ordered e a.1⟩,a.1⟩⟩
    have j : b.Nodup := (row_nodup n i).filter _
    have d : (t ++ b).Nodup := by
      refine List.nodup_append.mpr ⟨l,j,?_⟩
      rintro e w _ u rfl
      rw [← List.mem_toFinset,f,mem_filter] at w
      rw [← List.mem_toFinset,g,mem_filter] at u
      exact w.2.ne u.2
    have r : (t ++ b).toFinset = A.filter (fun e => e.1 < i+1) := by
      rw [List.toFinset_append,f,g]
      ext e
      simp only [mem_union,mem_filter]
      grind
    have one : (t.filter fun e => e.2 == i).toFinset = A.filter (fun e => e.2 = i) := by
      ext e
      simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq,mem_filter]
      rw [← List.mem_toFinset,f,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a =>
        ⟨⟨a.1,(h.ordered e a.1).1.trans_eq a.2⟩,a.2⟩⟩
    refine ⟨_,List.mem_flatMap.mpr ⟨t,m,List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨List.mem_sublists.mpr List.filter_sublist,?_⟩,rfl⟩⟩,d,r⟩
    rw [accept,decide_eq_true_eq]
    constructor
    · rw [← List.length_append,← List.toFinset_card_of_nodup d,r]
      exact (card_filter_le _ _).trans h.bound
    rcases Nat.eq_zero_or_pos i with z|z
    · exact .inl z
    right
    rw [← List.toFinset_card_of_nodup j,g,← List.toFinset_card_of_nodup (l.filter _),one]
    exact h.internal i z k

theorem complete (h : Plausible n A) : ∃ t ∈ casesAt n, t.Nodup ∧ t.toFinset = A := by
  obtain ⟨t,m,d,u⟩ := prefix_mem h n le_rfl
  exact ⟨t,m,d,u.trans (filter_true_of_mem (fun e i =>
    (h.ordered e i).1.trans_le (h.ordered e i).2))⟩

end Xu.Tiling.LevelSearch
